"""Recheck the sparse solver from source against the pinned counting cache."""

import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
REVIEW = ROOT / '.lake/sparse-verify-r2'
sys.path.insert(0, str(ROOT / '.counting'))

import build
import replay_solver
from windows_job import contain_process_tree


def main():
    contain_process_tree()
    build.require_resources()
    subprocess.run(
        ['git', 'diff', '--quiet', 'HEAD', '--', 'DSPP', 'DSPP.lean',
         'lake-manifest.json', 'lean-toolchain'],
        cwd=ROOT, check=True,
    )
    sibling = ROOT.parent / 'exponent-lean-counting'
    counting = sibling / '.counting'
    local_private = build.PRIVATE
    build.PRIVATE = counting
    build.UPSTREAM = sibling / '.upstream-counting/eth'
    build.PORT = REVIEW / 'counting-port'
    sources, imports = build.pinned_sources()
    build.PRIVATE = local_private
    build.OUTPUT = counting / 'lib'
    order = build.build_order(tuple(build.ENTRY_POINTS), imports)
    env, identity = build.build_environment()
    print(f'{len(sources)} sources with license and notice; toolchain/package identity {identity.decode()}', flush=True)
    print('Upstream cache aggregate', replay_solver.counting_identity(build.OUTPUT).hex(), flush=True)
    deadline = time.monotonic() + 600
    build.replay(order, sources, imports, env, identity, deadline, True)
    build.audit(env, deadline)

    build.LEAN_OPTIONS = [opt for opt in build.LEAN_OPTIONS if not opt.startswith('-Dexponentiation.threshold=')]
    build.MODULE_TIMEOUT = 900
    replay_solver.OUTPUT = REVIEW / 'lib'
    endpoints = [replay_solver.AUDIT, 'DSPP.Sparse.SolverOuterChecks']
    replay_solver.replay(endpoints, build.OUTPUT, time.monotonic() + 10800)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [replay_solver.OUTPUT, env['LEAN_PATH']]))
    for name in ('Verify.lean', 'VerifyRound2.lean'):
        probe = Path(__file__).with_name(name)
        result = build.run_checked([build.LEAN, *build.LEAN_OPTIONS, probe], 300, env)
        print(result.stdout, end='', flush=True)
        result.check_returncode()


if __name__ == '__main__':
    main()
