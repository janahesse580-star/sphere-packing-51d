"""Optional provenance check. Read only the pinned mathematical inputs.

Supply a local copy of verifications/general51_jointp6_20261117, or --fetch
for a direct read of its 16 input files. No upstream program is run.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import gcd, lcm
from pathlib import Path
import sys
from urllib.request import urlopen

if not __debug__:
    raise SystemExit("Run without -O")
sys.set_int_max_str_digits(100000)
DATA = Path(__file__).resolve().parents[1] / 'data'
ORIGIN = ('https://raw.githubusercontent.com/alexlegeartis/SpherePackings/'
          '1b95e843f074417369fe054a00c3a4dc007db098/'
          'verifications/general51_jointp6_20261117/')
PINS = '6f5af005e3914929088a2ac8b7ef5c48ab820b44fc38cc828e70fe82d785a5e7'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(path):
    manifest = (DATA / 'sources.json').read_bytes()
    assert sha(manifest) == PINS
    out = {}
    for name, row in json.loads(manifest).items():
        assert row['url'] == ORIGIN + name
        if path is None:
            with urlopen(row['url'], timeout=75) as response:
                raw = response.read(row['bytes'] + 1)
        else:
            raw = (path / name).read_bytes()
        assert len(raw) == row['bytes'] and sha(raw) == row['sha256'], name
        out[name] = json.loads(raw, parse_float=Q)
    assert len(out) == 16
    return out


def pack(v):
    d = lcm(*(x.denominator for x in v))
    return [d] + [int(d*x) for x in v]


def primitive(v):
    w = pack(v)[1:]
    g = gcd(*w)
    assert g > 0 and w[-1]
    if w[-1] < 0:
        g = -g
    return [x//g for x in w]


def derive(src):
    a = src['scalar/annular_certificate.json']
    b = src['scalar/caps/result.json']
    k = src['scalar/kernel.json']
    f = src['scalar/repaired.json']
    assert all(x['dimension'] == 51 for x in (a, b, k, f))
    assert k == src['geometry/dim51/frozen.json']
    assert Q(k['R']) == Q(19, 13) and k['powers'] == [6, 10, 14]
    assert Q(k['s']) == Q(a['s']) and Q(k['q']) == Q(a['q'])
    assert Q(a['d']) == Q(f['contact_x']) == 22 and Q(a['support_cut']) == Q(418, 13)
    assert f['x_convention'] == 'pi*r^2' and f['degree'] == 71
    assert list(map(Q, f['P'])) == list(map(Q, a['P']))
    assert Q(f['Q'][0]) == 1
    c = list(map(Q, k['co']))
    q = sum(c)
    assert len(c) == 30 and c[0] == 1 and min(c) >= 0 and q == Q(k['q'])
    blocks = []
    for weight, matrix in zip(c, k['B'], strict=True):
        w = [list(map(Q, row)) for row in matrix]
        assert w == [list(r) for r in zip(*w, strict=True)] and len(w) == 3
        blocks.append(pack([weight*w[i][j]/q**2 for i in range(3) for j in range(i, 3)]))
    # Store low-degree factors in a new normalization with constant coefficient 1.
    factors = []
    for root in f['factors']:
        if root['type'] == 'negative_linear':
            x = Q(root['a'])
            assert x > 0
            poly = [x, Q(1)]
        else:
            if root['type'] == 'positive_double':
                x, y = Q(root['mid']), Q(0)
            else:
                assert root['type'] == 'complex_pair'
                x, y = Q(root['re']), Q(root['im'])
            poly = [x*x + y*y, -2*x, Q(1)]
        factors.append(pack([x/poly[0] for x in poly[1:]]))
    # Only paid annuli need an allowance. The new sign proof fills all gaps.
    prev, total, paid = Q(22), Q(0), []
    for x, y in zip(a['rows'], b['rows'], strict=True):
        l, r, h = (Q(x[j]) for j in ('l', 'r', 'height'))
        assert [l, r, h] == [Q(y[j]) for j in ('l', 'r', 'height')]
        assert prev == l < r and h >= 0
        prev = r
        if h:
            u = src['scalar/caps/' + y['cap_certificate']]
            assert Q(u['s']) == 1 - 11/r and u['cap'] == y['cap']
            total += h*y['cap']
            paid.append([str(l), str(r), str(h), y['cap'], u['b'], primitive(list(map(Q, u['K'])))])
    assert prev == Q(a['cut']) == 180 and len(a['rows']) == 633
    assert len(paid) == 11 and total == Q(b['budget'])
    return dict(blocks=blocks, q=str(q), prior_vector=pack([Q(x)/q for x in k['z']]),
                prior_origin=str(Q(k['s'])), factors=factors, paid=paid)


def check(src):
    derived = derive(src)
    angular = {key: derived.pop(key) for key in ('blocks', 'q')}
    assert angular == json.loads((DATA / 'angular.json').read_bytes())
    assert derived == json.loads((DATA / 'comparison.json').read_bytes())
    sys.path.insert(0, str(DATA.parent))
    import verify
    p, q = verify.prior_pair(derived)
    f = src['scalar/repaired.json']
    assert p == list(map(Q, f['P'])) and q == list(map(Q, f['Q']))
    print("PASS   16 source hashes, normalized blocks, 144 radial coefficients, 633 annuli, 11 paid")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument('--fetch', action='store_true')
    choice.add_argument('--local', type=Path)
    args = parser.parse_args()
    check(load(args.local))
