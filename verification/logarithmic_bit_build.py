"""Rebuild the local Lean import closure in bounded, restartable stages."""

import argparse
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
options = args.parse_args()
root = Path.cwd()
private = root / ".heavy/harmonic-verification"
library = private / "lib"
manifest_path = root / "lake-manifest.json"
manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
toolchain = (root / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
lean = options.lean or Path.home() / ".elan/toolchains" / toolchain / "bin/lean.exe"
package_paths = []
for package in manifest["packages"]:
    package_dir = (root / manifest["packagesDir"] / package["name"]).resolve()
    git_package = ["git", "--no-optional-locks", "-c", f"safe.directory={package_dir.as_posix()}", "-C", package_dir]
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
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
assert "commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Unexpected compiler revision"
signature = {"lean": version, "manifest": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
             "sources": {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in modules.items()}}
journal = private / "build.json"
if journal.exists():
    checkpoint = json.loads(journal.read_text(encoding="utf-8"))
    assert checkpoint["signature"] == signature, "Inputs changed; use a new empty pane"
else:
    assert not library.exists(), "Unjournaled build output; use a new empty pane"
    checkpoint = {"signature": signature, "built": {}}
    journal.write_text(json.dumps(checkpoint), encoding="utf-8")
built = checkpoint["built"]
assert list(built) == list(modules)[:len(built)], "Checkpoint is not a dependency-ordered prefix"
for name, record in built.items():
    path = library / modules[name].with_suffix(".olean")
    assert hashlib.sha256(path.read_bytes()).hexdigest() == record["sha256"], f"Changed object: {name}"

flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true", "--threads=1"]
stage_start = time.monotonic()


def run(label, *arguments):
    if shutil.disk_usage(root).free < 6 * 2**30:
        raise SystemExit("Free disk below 6 GiB; checkpoint retained")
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


print(f"Starting with {len(built)}/{len(modules)} clean objects", flush=True)
for name, source in list(modules.items())[len(built):]:
    if time.monotonic() - stage_start >= options.stage_seconds:
        print(f"Checkpoint: {len(built)}/{len(modules)} clean objects", flush=True)
        raise SystemExit(0)
    output = library / source.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    elapsed = run(name, "-o", output, source)
    built[name] = {"sha256": hashlib.sha256(output.read_bytes()).hexdigest(), "seconds": elapsed}
    temp = journal.with_suffix(".tmp")
    temp.write_text(json.dumps(checkpoint), encoding="utf-8")
    temp.replace(journal)

print(f"Fresh source closure: {len(built)} modules, {sum(r['seconds'] for r in built.values()):.2f}s", flush=True)
run("audit", "verification/LogarithmicBitAudit.lean")
generated = private / "IndexedSolver.c"
run("indexed-C", "-c", generated, "DSPP/Logarithmic/IndexedSolver.lean")
source = generated.read_text(encoding="utf-8")
entry = re.search(r"^LEAN_EXPORT lean_object\* l_DSPP_Logarithmic_Preprocess_IndexedBinaryInput_solve"
                  r"\([^\n]*\)\{([^}]+)\}", source, re.M)
assert entry is not None, "Missing generated indexed solver body"
assert re.search(r"= l_List_finRange\(v_m_\d+_\);[\s\S]*= l_\w*solveRational\w*\(", entry[1]), (
    "The previous eager setup check must be adapted to the generated call order"
)
print("Generated indexed C builds the arc range before entering solveRational.", flush=True)
audit = (private / "audit.log").read_text(encoding="utf-8")
axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", audit)
assert len(axioms) >= 10, "Incomplete axiom report"
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert all({name.strip() for name in line.split(",")} <= allowed for line in axioms), axioms
print(f"Audited axiom dependencies of {len(axioms)} declarations.", flush=True)
print(audit, end="", flush=True)
