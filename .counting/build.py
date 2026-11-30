from __future__ import annotations

import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding='utf-8', errors='backslashreplace')

root = Path.cwd()
proof = root / '.upstream-counting' / 'eth' / 'proof'
port = root / '.counting' / 'port'
home = Path(os.environ['USERPROFILE'])
tool = home / '.elan' / 'toolchains' / 'leanprover--lean4---v4.36.0' / 'bin'
out = root / '.counting' / 'lib'
env = dict(os.environ)


def package_paths():
    manifest = json.loads((root / 'lake-manifest.json').read_text(encoding='utf-8'))
    packages = manifest['packages']
    pinned_mathlib = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
    if not any(p['name'] == 'mathlib' and p['rev'] == pinned_mathlib for p in packages):
        sys.exit(f'Expected Mathlib {pinned_mathlib} in lake-manifest.json')
    dirs = []
    for package in reversed(packages):
        directory = (root / manifest['packagesDir'] / package['name']).resolve()
        actual = subprocess.check_output([
            'git', '-c', f'safe.directory={directory.as_posix()}', '-C', str(directory),
            'rev-parse', 'HEAD',
        ], text=True).strip()
        if actual != package['rev']:
            sys.exit(f'Package revision mismatch: {directory} ({actual})')
        dirs.append(directory / '.lake' / 'build' / 'lib' / 'lean')
    return dirs


local_lib = root / '.lake' / 'build' / 'lib' / 'lean'
env['LEAN_PATH'] = os.pathsep.join(map(str, [out, *package_paths(), local_lib]))

DERIVATIVE_PORT = {
    'Borel': ('125465bdfc9351ae76165ee7e94b0cdbe9002a3f760e4ab4fac0b61344ff559e', 11),
    'Bra': ('216bb98423620a2dc92ebd611ee148af16f5b2d2fb20bbdb65ab9956ac3a6941', 2),
    'Coeff': ('444b3436008459d6a789d7387754b30d54f51ef667a679449b847d3c3cfb7983', 1),
    'Normal': ('684c1c0e05e5d6d4a25af5e147e915fae914b461ea8eed86097828cad47da285', 21),
    'NormalL': ('358f9da30d5be044e0063a4a9bad5a2fe6d7df535e43e12b8770fc715f55ea27', 2),
    'PDeriv': ('bad78f9a808a1326559930eef508d6b9892f7358e7414b332b7e8bcbbca342e8', 20),
    'Y': ('db92f6c1f3d88453561c0de098703e2ba2fdd0e258fa2fe0c7168f64d5bcc894', 8),
    'Y2': ('e79cd644ca83e75e84621a1f7f4247c45670fb1705ccb61927f7d6a9a4ae013b', 11),
    'YY': ('05c28be1a36822eae36c4aba06746cd68bcf8e8db7e684f16334e64530231d4d', 3),
}


def source_for_build(name, path):
    patch = DERIVATIVE_PORT.get(name.removeprefix('GeneralPieces.GenF.'))
    if not name.startswith('GeneralPieces.GenF.') or patch is None:
        return path
    original = path.read_bytes()
    expected, count = patch
    if hashlib.sha256(original).hexdigest() != expected:
        sys.exit(f'Pinned source checksum mismatch: {path}')
    patched, changed = re.subn(rb'\bpderiv (A|R|S|Tv) ', rb'pderiv (R := \1) ', original)
    if changed != count:
        sys.exit(f'Unexpected derivative calls: {path}')
    target = port / path.relative_to(proof)
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_bytes() != patched:
        target.write_bytes(patched)
    return target

sources = {}
imports = {}
for path in proof.rglob('*.lean'):
    relative = path.relative_to(proof)
    name = '.'.join(relative.parts[1:])[:-5] if len(relative.parts) > 1 else path.stem
    path = source_for_build(name, path)
    txt = path.read_text(encoding='utf-8-sig')
    sources[name] = path
    imports[name] = set(re.findall(r'^(?:(?:public|private|meta) )*import ([\w.]+)', txt, re.M))

ends = ('CountedInstance.Main', 'CountedRecursion.Main', 'ExplicitCost.GroupingLemma',
        'ExplicitCost.GroupingPoly', 'GeneralPieces.Num.PartA', *sys.argv[1:])
if len(sys.argv) > 1 and sys.argv[1] == '--env':
    sys.exit(subprocess.call(sys.argv[2:], env=env))
if len(sys.argv) > 1 and sys.argv[1] == '--only':
    ends = tuple(sys.argv[2:])
    if not ends or not set(ends) <= sources.keys():
        sys.exit('Pass one or more known modules after --only')

closure = set()
def visit(name):
    if name not in sources or name in closure:
        return
    closure.add(name)
    for imported in imports[name]:
        visit(imported)
for name in ends:
    visit(name)

def compiled_path(name):
    return out.joinpath(*name.split('.')).with_suffix('.olean')

def compile_module(name):
    path = sources[name]
    target = compiled_path(name)
    target.parent.mkdir(parents=True, exist_ok=True)
    source_root = port if path.is_relative_to(port) else proof
    root_dir = source_root / path.relative_to(source_root).parts[0]
    if path.parent == source_root:
        root_dir = source_root
    cmd = [str(tool / 'lean.exe'), '--threads=1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
           '-Dpp.unicode.fun=true', '-Dexponentiation.threshold=2048',
           '-R', str(root_dir), '-o', str(target), str(path)]
    result = subprocess.run(cmd, env=env, encoding='utf-8', errors='replace', capture_output=True)
    return name, result.returncode, result.stdout + result.stderr

def cached(name):
    target = compiled_path(name)
    return target.exists() and target.stat().st_mtime >= sources[name].stat().st_mtime

def main():
    print(f'{len(closure)} modules: {len(set().union(*(imports[x] for x in closure)) - closure)} external imports', flush=True)
    done = set(x for x in closure if cached(x))
    pending = closure - done
    failed = set()
    print(f'{len(done)} cached', flush=True)
    with cf.ThreadPoolExecutor(max_workers=1) as pool:
        active = {}
        while pending or active:
            if not failed:
                ready = sorted(x for x in pending if (imports[x] & closure) <= done)
                for name in ready[:1 - len(active)]:
                    available = shutil.disk_usage(root).free
                    if available < 5_025_000_000:
                        print(f'Stopping at {available:,} free bytes with {len(done)}/{len(closure)} built '
                              'to keep 5 GB free', flush=True)
                        return 2
                    pending.remove(name)
                    active[pool.submit(compile_module, name)] = name
            if not active:
                break
            finished, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for f in finished:
                active.pop(f)
                name, code, output = f.result()
                if code:
                    failed.add(name)
                    print(f'FAILED: {name}\n{output}', flush=True)
                else:
                    done.add(name)
                    if len(done) % 25 == 0:
                        print(f'{len(done)}/{len(closure)} built', flush=True)
    print(f'{len(done)}/{len(closure)} built; {len(failed)} failed', flush=True)
    sys.exit(int(done != closure))

sys.exit(main())
