"""Offline release check. Run with Python 3.11+ and assertions enabled."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def manifest():
    seen = set()
    for line in (ROOT / 'SHA256SUMS').read_text('utf8').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  ([A-Za-z0-9./_-]+)', line)
        if not match:
            raise ValueError('Malformed SHA256SUMS line')
        digest, name = match.groups()
        path = ROOT / name
        if (name in seen or name == 'SHA256SUMS' or
                path.resolve().relative_to(ROOT).as_posix() != name or
                sha256(path.read_bytes()).hexdigest() != digest):
            raise ValueError('Duplicate path or content mismatch: ' + name)
        seen.add(name)
    required = {
        'verify.py', 'cube.py', 'data/radial.json', 'data/angular.json',
        'data/comparison.json', 'formal/SpherePacking51.lean', 'formal/build.py',
        'paper/sphere-packing-51d.tex', 'paper/sphere-packing-51d.pdf',
        'audit/check.py', 'audit/link.py', 'audit/tests.py', 'audit/closed_form.py',
    }
    assert required <= seen, required - seen
    print('PASS   SHA-256 for', len(seen), 'distributed files', flush=True)


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit('Use Python 3.11 or later without -O')
    manifest()
    for args in (['verify.py'], ['audit/link.py'], ['audit/tests.py'],
                 ['audit/closed_form.py'], ['formal/build.py', '--list']):
        print('Running', *args, flush=True)
        proc = subprocess.run([sys.executable, '-X', 'utf8', '-E', '-B', '-S', *args],
                              cwd=ROOT, stdin=subprocess.DEVNULL, check=True,
                              stdout=subprocess.PIPE if args[-1] == '--list' else None)
        if proc.stdout is not None:
            modules = [line.split()[1].decode('utf8').replace('.', '/') + '.lean'
                       for line in proc.stdout.splitlines()]
            assert len(modules) == len(set(modules)) == 141
            assert modules[-1] == 'SpherePacking51.lean'
            print('PASS  ', len(modules), 'local Lean source dependencies')
    print('PASS   offline arithmetic, input agreement and diagnostics')
    print('Lean compilation and online provenance checks are separate. See docs/verification.md.')


if __name__ == '__main__':
    main()
