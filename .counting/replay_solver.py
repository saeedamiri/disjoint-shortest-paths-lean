"""Rebuild the sparse solver from tracked sources and a pinned counting library."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

import build
from windows_job import contain_process_tree


ROOT = build.ROOT
OUTPUT = ROOT / ".lake/sparse-replay/lib"
AUDIT = "DSPP.Sparse.SolverChecks"
REQUIRED_AUDITS = {
    "DSPP.Sparse.CountingProvider.exists_counted_prepared_tape",
    "DSPP.Sparse.exists_concrete_rational_solver",
    "DSPP.Sparse.exists_rational_solver_bit_envelope",
    "DSPP.Sparse.exists_rational_wire_driver",
    "DSPP.Sparse.exists_measured_rational_wire_driver",
}


def solver_sources():
    paths = [ROOT / "DSPP.lean", *(ROOT / "DSPP").rglob("*.lean")]
    sources = {}
    imports = {}
    for path in paths:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        data = path.read_bytes()
        sources[module] = path, data
        imports[module] = set(build.IMPORT.findall(data.decode("utf-8")))
    return sources, imports


def counting_identity(library):
    stamps = sorted(library.rglob("*.build-key"))
    if len(stamps) != 633 or any(not p.with_suffix(".olean").is_file() for p in stamps):
        sys.exit(f"Expected a complete 633-module counting replay at {library}")
    identity = hashlib.sha256()
    for stamp in stamps:
        identity.update(stamp.relative_to(library).as_posix().encode())
        identity.update(b"\0")
        identity.update(stamp.read_bytes())
    return identity.digest()


def check_axioms(output):
    results = {}
    for theorem, listing in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M):
        results[theorem] = {axiom.strip() for axiom in listing.split(",") if axiom.strip()}
    for theorem in re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.M):
        results[theorem] = set()
    if not REQUIRED_AUDITS <= results.keys() or any(
        axioms - build.STANDARD_AXIOMS for axioms in results.values()
    ):
        sys.exit("Sparse solver axiom audit failed")


def replay(ends, counting_lib, deadline):
    sources, imports = solver_sources()
    if missing := set(ends) - sources.keys():
        sys.exit(f"Unknown sparse solver modules: {', '.join(sorted(missing))}")
    order = build.build_order(ends, imports)
    env, identity = build.build_environment()
    counting_key = counting_identity(counting_lib)
    _, *packages = env["LEAN_PATH"].split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [OUTPUT, counting_lib, *packages]))
    keys = {}
    for number, module in enumerate(order, 1):
        path, data = sources[module]
        dependencies = sorted(imports[module] & sources.keys())
        key = hashlib.sha256(b"\0".join(
            [identity, counting_key, module.encode(), data, *(keys[dep] for dep in dependencies)]
        )).hexdigest().encode()
        keys[module] = key
        target = OUTPUT.joinpath(*module.split(".")).with_suffix(".olean")
        stamp = target.with_suffix(".build-key")
        if module not in ends and target.is_file() and stamp.is_file() and stamp.read_bytes() == key:
            continue
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            sys.exit(f"Replay window ended before {module}")
        stamp.unlink(missing_ok=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f"{number}/{len(order)} {module}", flush=True)
        step = build.run_checked(
            [build.LEAN, *build.LEAN_OPTIONS, "-R", ROOT, "-o", target, path],
            min(build.MODULE_TIMEOUT, remaining), env,
        )
        if step.stdout:
            print(step.stdout, end="", flush=True)
        if step.returncode:
            sys.exit(f"Failed to check {module}")
        if module == AUDIT:
            check_axioms(step.stdout)
        stamp.write_bytes(key)
    print(f"{len(order)}/{len(order)} sparse solver modules checked", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counting-lib", type=Path, default=build.OUTPUT)
    parser.add_argument("--only", nargs="+", default=[AUDIT], metavar="MODULE")
    parser.add_argument("--time-limit", type=int, required=True, metavar="SECONDS")
    args = parser.parse_args()
    if args.time_limit < 1:
        parser.error("--time-limit must be positive")
    contain_process_tree()
    replay(args.only, args.counting_lib.resolve(), time.monotonic() + args.time_limit)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
    try:
        main()
    except subprocess.TimeoutExpired as error:
        sys.exit(f"Compiler exceeded its {error.timeout:.0f}-second limit")
