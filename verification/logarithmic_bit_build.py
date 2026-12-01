"""Rebuild the local Lean import closure in bounded, restartable stages."""

import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--stage-seconds", type=int, default=1500)
args.add_argument("--module-seconds", type=int, default=420)
args.add_argument("--lean", type=Path)
args.add_argument("--plan", action="store_true")
args.add_argument("--reconcile-from", help="source revision of an earlier clean checkpoint")
args.add_argument("--checkpoint-only", action="store_true", help="verify checkpoint without starting Lean")
args.add_argument("--probes-library", type=Path, help="run probes against a preliminary candidate library")
options = args.parse_args()
root = Path.cwd()
private = root / ".heavy/harmonic-verification"
library = private / "lib"
if options.probes_library:
    private = private / "probes"
    library = options.probes_library.resolve(strict=True)
manifest_path = root / "lake-manifest.json"
manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
toolchain = (root / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
lean = options.lean or Path.home() / ".elan/toolchains" / toolchain / "bin/lean.exe"
package_paths = []
for package in manifest["packages"]:
    package_dir = root / manifest["packagesDir"] / package["name"]
    actual_dir = package_dir.resolve()
    git_package = ["git", "--no-optional-locks", "-c", f"safe.directory={actual_dir.as_posix()}", "-C", actual_dir]
    revision = subprocess.check_output([*git_package, "rev-parse", "HEAD"], text=True).strip()
    if revision != package["rev"]:
        raise SystemExit(f"{package['name']}: got {revision}, expected {package['rev']}")
    if subprocess.check_output([*git_package, "status", "--porcelain", "--untracked-files=no"]).strip():
        raise SystemExit(f"{package['name']}: tracked sources differ from the pinned revision")
    print(f"package {package['name']}: {revision}", flush=True)
    cache = package_dir / ".lake/build/lib/lean"
    if cache.is_dir():
        package_paths.append(cache)

modules = {}
imports = re.compile(r"^(?:(?:public|meta)\s+)*import\s+((?:DSPP(?:[.\w]+)?\s*)+)", re.M)


def visit(name):
    if name in modules:
        return
    path = Path(*name.split(".")).with_suffix(".lean")
    for match in imports.finditer(path.read_text(encoding="utf-8-sig")):
        for dependency in match[1].split():
            visit(dependency)
    modules[name] = path


for target in ("DSPP", "DSPP.Logarithmic.SolverExamples", "DSPP.Logarithmic.CellBitExamples",
               "DSPP.Logarithmic.IndexedBitExamples"):
    visit(target)

if options.plan:
    print(f"{len(modules)} modules in dependency order: {', '.join(modules)}")
    raise SystemExit(0)

private.mkdir(parents=True, exist_ok=True)
env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [library, *package_paths]))}
flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true", "--threads=1"]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


journal = private / "build.json"
checkpoint = json.loads(journal.read_text(encoding="utf-8")) if journal.exists() else None
if options.checkpoint_only:
    assert checkpoint is not None, "Missing checkpoint"
    version = checkpoint["signature"]["lean"]
else:
    version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
assert "commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Unexpected compiler revision"
signature = {"lean": version, "flags": flags, "manifest": sha256(manifest_path.read_bytes()),
             "sources": {name: sha256(path.read_bytes()) for name, path in modules.items()}}

if options.probes_library:
    assert not options.checkpoint_only and not options.reconcile_from
    checkpoint = {"signature": signature, "built": {}}
elif checkpoint is None:
    assert not library.exists(), "Unjournaled build output; use a new empty pane"
    checkpoint = {"signature": signature, "built": {}}
built = checkpoint["built"]
assert list(built) == list(modules)[:len(built)], "Checkpoint is not a dependency-ordered prefix"
for name, record in built.items():
    path = library / modules[name].with_suffix(".olean")
    assert sha256(path.read_bytes()) == record["sha256"], f"Changed object: {name}"


def save_checkpoint():
    temp = journal.with_suffix(".tmp")
    temp.write_text(json.dumps(checkpoint), encoding="utf-8")
    temp.replace(journal)


previous = checkpoint["signature"]
if previous != signature:
    if options.reconcile_from:
        def old_blob(path):
            return subprocess.check_output(["git", "show", f"{options.reconcile_from}:{Path(path).as_posix()}"])

        def matches_blob(path):
            return old_blob(path).replace(b"\r\n", b"\n") == Path(path).read_bytes().replace(b"\r\n", b"\n")

        old_driver = ast.parse(old_blob("verification/logarithmic_bit_build.py"))
        old_flags = next(ast.literal_eval(s.value) for s in old_driver.body
                         if isinstance(s, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "flags"
                                                               for t in s.targets))
        assert old_flags == flags == previous.get("flags", old_flags), "Changed compiler flags"
        for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            assert matches_blob(path), f"Changed {path}"
        assert previous["lean"] == version and previous["manifest"] == signature["manifest"]
        for name in built:
            assert matches_blob(modules[name]) and previous["sources"][name] == signature["sources"][name], (
                f"Changed source or previous revision mismatch: {name}"
            )
        print(f"Reconciled {len(built)} unchanged source and object checksums with {options.reconcile_from}.",
              flush=True)
    else:
        raise SystemExit("Inputs changed; use a new pane or verify the prior prefix")
checkpoint["signature"] = signature
if options.checkpoint_only:
    raise SystemExit(0)
if not options.probes_library:
    save_checkpoint()

stage_start = time.monotonic()
generated_modules = {
    "DSPP.Logarithmic.CellEnumeration": "CellEnumeration.c",
    "DSPP.Logarithmic.PreprocessData": "PreprocessData.c",
    "DSPP.Logarithmic.SolverInput": "SolverInput.c",
    "DSPP.Logarithmic.IndexedSolver": "IndexedSolver.c",
}


def run(label, *arguments):
    if shutil.disk_usage(root).free < 6 * 2**30:
        raise SystemExit("Free disk below 6 GiB; checkpoint retained")
    heartbeat = root.parent.parent / ".watchdog/heartbeat"
    if not heartbeat.is_file() or time.time() - heartbeat.stat().st_mtime >= 120:
        raise SystemExit("Watchdog heartbeat missing or stale; checkpoint retained")
    log = private / f"{label}.log"
    start = time.monotonic()
    with log.open("wb") as output:
        result = subprocess.run([lean, *flags, *arguments], env=env, stdout=output, stderr=subprocess.STDOUT,
                                timeout=options.module_seconds)
    elapsed = round(time.monotonic() - start, 2)
    print(f"{label}: exit {result.returncode}, {elapsed:.2f}s", flush=True)
    if result.returncode:
        print(log.read_text(encoding="utf-8", errors="replace")[-4000:], flush=True)
        raise SystemExit(result.returncode)
    return elapsed


if options.probes_library:
    print(f"Preliminary probes with imported objects from {library}", flush=True)
else:
    print(f"Starting with {len(built)}/{len(modules)} clean objects", flush=True)
    for name, source in list(modules.items())[len(built):]:
        if time.monotonic() - stage_start >= options.stage_seconds:
            print(f"Checkpoint: {len(built)}/{len(modules)} clean objects", flush=True)
            raise SystemExit(0)
        output = library / source.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        c_path = private / generated_modules[name] if name in generated_modules else None
        c_flags = ["-c", c_path] if c_path else []
        elapsed = run(name, "-o", output, *c_flags, source)
        record = {"sha256": sha256(output.read_bytes()), "seconds": elapsed}
        if c_path:
            record["generated"] = sha256(c_path.read_bytes())
        built[name] = record
        save_checkpoint()

    print(f"Fresh source closure: {len(built)} modules, {sum(r['seconds'] for r in built.values()):.2f}s", flush=True)
run("membership-runtime", "--run", "verification/CellMembershipSetup.lean")
run("membership-branches", "verification/CellMembershipBranches.lean")
run("audit", "verification/LogarithmicBitAudit.lean")


def c_function(filename, identifier):
    name = next(module for module, file in generated_modules.items() if file == filename)
    path = private / filename
    if "generated" not in built.get(name, {}):
        run(f"{name}-C", "-c", path, modules[name])
        built.setdefault(name, {})["generated"] = sha256(path.read_bytes())
    else:
        assert sha256(path.read_bytes()) == built[name]["generated"], f"Changed generated C: {name}"
    code = path.read_text(encoding="utf-8")
    body = re.search(rf"^LEAN_EXPORT [^\n]*\b{identifier}\([^\n]*\)\{{\n(.*?)(?=^LEAN_EXPORT |\Z)",
                     code, re.M | re.S)
    assert body is not None, f"Missing generated body: {identifier}"
    return body[1]


entry = c_function("IndexedSolver.c", "l_DSPP_Logarithmic_Preprocess_IndexedBinaryInput_solve")
assert re.search(r"= l_List_finRange\(v_m_\d+_\);[\s\S]*= l_\w*solveRational\w*\(", entry)
print("Generated indexed C builds the arc range before entering solveRational.", flush=True)
cell_prefix = "l_DSPP_Logarithmic_CellTests_"
for name in ("inBox", "test"):
    body = c_function("CellEnumeration.c", f"{cell_prefix}{name}___redArg")
    ranges = re.findall(r"(\w+) = l_List_finRange\([^;]+;", body)
    assert len(ranges) == 1, name
    sequence = re.findall(r" = (l_List_(?:all|find_x3f)\w*)\(([^;]*)\);", body)
    assert len(sequence) == (1 if name == "inBox" else 4), (name, sequence)
    assert all(arguments.endswith(ranges[0]) for _, arguments in sequence), (name, sequence)
    assert sequence[0][0].startswith("l_List_all")
    assert sum(callee.startswith("l_List_find_x3f") for callee, _ in sequence) == (name == "test")
search = c_function("CellEnumeration.c", "l_List_find_x3f___at___00DSPP_Logarithmic_CellTests_test_spec__0___redArg")
assert "goto _start;" in search and re.search(r"lean_alloc_ctor\(1, 1, 0\);[^}]+return", search)
print("Generated cell membership reuses one range and its first-outside search returns on the first hit.", flush=True)
conflict_name = "l_DSPP_Logarithmic_Preprocess_conflictingTerminals___redArg"
conflict = c_function("SolverInput.c", conflict_name)
conflict_row = c_function("SolverInput.c", f"{conflict_name}___lam__1")
assert conflict.count(" = l_List_finRange(") == 1 and " = l_List_any___redArg(" in conflict
assert "l_List_finRange(" not in conflict_row and " = l_List_any___redArg(" in conflict_row
reachable = c_function("PreprocessData.c", "l_DSPP_Logarithmic_Preprocess_terminalReachable")
assert reachable.count(" = l_List_finRange(") == 1 and " = l_List_all" in reachable
print("Generated terminal conflict and reachability scans each build one index range.", flush=True)
audit = (private / "audit.log").read_text(encoding="utf-8")
axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", audit)
assert len(axioms) == 14, "Incomplete axiom report"
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert all({name.strip() for name in line.split(",")} <= allowed for line in axioms), axioms
print(f"Audited axiom dependencies of {len(axioms)} declarations.", flush=True)
print((private / "membership-runtime.log").read_text(encoding="utf-8"), end="", flush=True)
print(audit, end="", flush=True)
