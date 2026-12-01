"""Replay outer solver modules against the checked join and counting imports."""
import argparse
import os
import shutil
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LOCAL = ROOT / '.lake/sparse-outer/lib'
BASE = ROOT.parent / 'exponent-lean-sparse-solver/.lake/build/lib/lean'
COUNTING = ROOT.parent / 'exponent-lean-counting/.counting/lib'
sys.path.insert(0, str(ROOT / '.counting'))
import build
from windows_job import contain_process_tree

VERIFY_MODULE = 'tracks.exponent-lean-sparse-solver.Verify'

MODULES = (
    'DSPP.Logarithmic.RationalPrecision',
    'DSPP.Logarithmic.ArithmeticTrace',
    'DSPP.Logarithmic.WeightTrace',
    'DSPP.Logarithmic.RelaxationTrace',
    'DSPP.Logarithmic.PreparedBitScan',
    'DSPP.Logarithmic.PreparedBitTables',
    'DSPP.Logarithmic.PreparedBitData',
    'DSPP.Logarithmic.PreparedBitSort',
    'DSPP.Logarithmic.PreparedBitOrder',
    'DSPP.Sparse.SolverOuterPrep',
    'DSPP.Sparse.SolverWire',
    'DSPP.Sparse.CountingLevels',
    'DSPP.Sparse.SolverOuterSetup',
    'DSPP.Sparse.SolverOuterExtract',
    'DSPP.Sparse.SolverOuterFront',
    'DSPP.Sparse.SolverOuterDriver',
    'DSPP.Sparse.SolverPreparedTape',
    'DSPP.Sparse.SolverRecovery',
    'DSPP.Sparse.SolverStructuralScans',
    'DSPP.Sparse.SolverStructuralRows',
    'DSPP.Sparse.SolverStructuralCells',
    'DSPP.Sparse.SolverStructuralOrder',
    'DSPP.Sparse.SolverStructuralSplits',
    'DSPP.Sparse.SolverStructuralTrace',
    'DSPP.Sparse.SolverStructuralPower',
    'DSPP.Sparse.SolverOuterWitness',
    'DSPP.Sparse.SolverOuterRecovery',
    'DSPP.Sparse.SolverOuterRoot',
    'DSPP.Sparse.SolverOuterSelect',
    'DSPP.Sparse.SolverOuterJoin',
    'DSPP.Sparse.SolverOuterComposition',
    'DSPP.Sparse.SolverOuterPower',
    'DSPP.Sparse.SolverWireCertificate',
    'DSPP.Sparse.SolverOuterCertificate',
    'DSPP.Sparse.SolverOuterChecks',
    'DSPP',
    'DSPP.Sparse.SolverChecks',
    VERIFY_MODULE,
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--keep-going', action='store_true')
    parser.add_argument('--base-lib', type=Path, default=BASE)
    parser.add_argument('--counting-lib', type=Path, default=COUNTING)
    parser.add_argument('--time-limit', type=int, default=2400, help='maximum batch duration in seconds')
    parser.add_argument('modules', nargs='*', metavar='MODULE')
    args = parser.parse_args()
    if args.time_limit < 1:
        parser.error('Time limit must be positive')
    unknown = set(args.modules) - set(MODULES)
    if unknown:
        parser.error('Unknown modules: ' + ', '.join(sorted(unknown)))
    contain_process_tree()
    build.require_resources()
    if not LOCAL.exists():
        incoming = LOCAL.with_name('incoming-lib')
        shutil.copytree(args.base_lib, incoming, dirs_exist_ok=True)
        incoming.rename(LOCAL)
    env, _ = build.build_environment()
    _, *packages = env['LEAN_PATH'].split(os.pathsep)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [LOCAL, args.counting_lib.resolve(), *packages]))
    options = [opt for opt in build.LEAN_OPTIONS if not opt.startswith('-Dexponentiation.threshold=')]
    deadline = time.monotonic() + args.time_limit
    failed = False
    for module in (args.modules or MODULES):
        remaining = deadline - time.monotonic()
        if remaining < 1:
            print(f'Batch deadline reached before {module}', file=sys.stderr)
            sys.exit(1)
        path = Path(*module.split('.'))
        target = LOCAL / path.with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        print(module, flush=True)
        result = build.run_checked(
            [build.LEAN, *options, '-R', ROOT, '-o', target, ROOT / path.with_suffix('.lean')],
            min(300, remaining), env,
        )
        print(result.stdout, end='', flush=True)
        if result.returncode:
            failed = True
            if not args.keep_going:
                result.check_returncode()
    if failed:
        sys.exit(1)


if __name__ == '__main__':
    main()
