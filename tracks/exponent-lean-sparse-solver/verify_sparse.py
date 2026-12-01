"""Check the pinned counting cache, replay the solver, and run review probes."""

import argparse
import os
import shutil
import sys
import time
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
FOCUSED_OUTPUT = ROOT / '.lake/sparse-focus/lib'
JOIN_MODULES = (
    'DSPP.Sparse.SolverDirectEnumeration',
    'DSPP.Sparse.SolverJoin',
    'DSPP.Sparse.SolverJoinCharge',
    'DSPP.Sparse.SolverOperationCharge',
    'DSPP.Sparse.SolverConcrete',
    'DSPP.Sparse.SolverJoinProtocol',
    'DSPP.Sparse.SolverDirectRecords',
    'DSPP.Sparse.SolverBitTrials',
    'DSPP.Sparse.SolverBitBudget',
    'DSPP.Sparse.SolverPreparedTape',
    'DSPP.Sparse.SolverBitTraversal',
    'DSPP.Sparse.SolverPrefixCharge',
    'DSPP.Sparse.SolverReplayCharge',
    'DSPP.Sparse.SolverRationalCache',
    'DSPP.Sparse.SolverRationalBit',
    'DSPP.Sparse.SolverRationalCertificate',
)
sys.path.insert(0, str(ROOT / '.counting'))

import build
import replay_outer
import replay_solver
from windows_job import contain_process_tree

FOCUSED_MODULES = tuple(dict.fromkeys(
    JOIN_MODULES + tuple(module for module in replay_outer.MODULES if module != replay_outer.VERIFY_MODULE)
))


def focused_replay(env, first, time_limit):
    build.require_resources()
    # Lean chooses one library root for a top-level module namespace.
    if first is None:
        shutil.copytree(ROOT / '.lake/build/lib/lean', FOCUSED_OUTPUT, dirs_exist_ok=True)
    start = FOCUSED_MODULES.index(first) if first else 0
    deadline = time.monotonic() + time_limit
    options = [opt for opt in build.LEAN_OPTIONS if not opt.startswith('-Dexponentiation.threshold=')]
    for module in FOCUSED_MODULES[start:]:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            sys.exit(f'Focused replay window ended before {module}')
        path = Path(*module.split('.'))
        target = FOCUSED_OUTPUT / path.with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        print(module, flush=True)
        result = build.run_checked(
            [build.LEAN, *options, '-R', ROOT, '-o', target, ROOT / path.with_suffix('.lean')],
            min(600, remaining), env,
        )
        print(result.stdout, end='', flush=True)
        result.check_returncode()
        if module == replay_solver.AUDIT:
            replay_solver.check_axioms(result.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--probe-only', action='store_true')
    parser.add_argument('--focused', action='store_true', help='use the candidate library for untouched imports')
    parser.add_argument('--from-module', choices=FOCUSED_MODULES, help='resume a focused replay')
    parser.add_argument('--time-limit', type=int, default=5400, help='maximum focused replay duration in seconds')
    args = parser.parse_args()
    if args.time_limit < 1:
        parser.error('Time limit must be positive')
    contain_process_tree()
    sibling = ROOT.parent / 'exponent-lean-counting'
    counting_lib = sibling / '.counting/lib'
    if not args.probe_only:
        private = build.PRIVATE
        build.PRIVATE = sibling / '.counting'
        build.UPSTREAM = sibling / '.upstream-counting/eth'
        build.PORT = ROOT / '.lake/sparse-replay/counting-port'
        sources, imports = build.pinned_sources()
        build.PRIVATE = private
        build.OUTPUT = counting_lib
        print(f'{len(sources)} pinned Lean sources, license and notice verified', flush=True)
        order = build.build_order(tuple(build.ENTRY_POINTS), imports)
        print('Counting build-key identity:', replay_solver.counting_identity(counting_lib).hex(), flush=True)
        env, identity = build.build_environment()
        deadline = time.monotonic() + 600
        build.replay(order, sources, imports, env, identity, deadline, True)
        build.audit(env, deadline)
        if not args.focused:
            replay_solver.replay([replay_solver.AUDIT], counting_lib, time.monotonic() + 6600)
        build.OUTPUT = private / 'lib'

    env, _ = build.build_environment()
    _, *packages = env['LEAN_PATH'].split(os.pathsep)
    local = FOCUSED_OUTPUT if args.focused else replay_solver.OUTPUT
    env['LEAN_PATH'] = os.pathsep.join(map(str, [local, counting_lib, *packages]))
    if args.focused and not args.probe_only:
        focused_replay(env, args.from_module, args.time_limit)
    probe = Path(__file__).with_name('Verify.lean')
    result = build.run_checked([build.LEAN, *build.LEAN_OPTIONS, probe], 180, env)
    print(result.stdout, end='', flush=True)
    return result.returncode


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8', errors='backslashreplace')
    sys.exit(main())
