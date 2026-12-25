"""Offline diagnostic tests. They are separate from the positive proof run."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import random
import sys

if not __debug__:
    raise SystemExit('Assertions required')
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify as v
import cube as c


def reject(label, run):
    try:
        run()
    except AssertionError:
        print('REJECT', label)
        return
    raise RuntimeError('Accepted an invalid case: '+label)


def arithmetic():
    # Endpoints and interior of boxes, including all eight vertices.
    rng = random.Random(51)
    points = list(product((-1, 1), repeat=3)) + [(0, 0, 0)]
    points += [tuple(Q(rng.randint(-8, 8), 8) for _ in range(3)) for _ in range(10)]
    def make():
        def triple():
            return tuple(rng.randrange(-c.S, c.S) for _ in range(3))
        return c.Jet(rng.randrange(-c.S, c.S), triple(), triple(), triple(), 17)
    def at(j, p):
        x, y, z = p
        terms = (1, x, y, z, x*x, y*y, z*z, x*y, x*z, y*z)
        return sum(a*b for a, b in zip((j.c, *j.g, *j.d, *j.h), terms, strict=True))
    for _ in range(40):
        a, b = make(), make()
        ab = a*b
        for p in points:
            for i, j in product((-1, 1), repeat=2):
                actual = Q((at(a, p)+i*a.e)*(at(b, p)+j*b.e), c.S)
                assert abs(actual-at(ab, p)) <= ab.e
                assert actual <= ab.upper()
    for x in [c.S, c.S+1, 9*c.S//8, 19*c.S//13]:
        a = c.Jet(x, (x-c.S, 0, 0))
        b = c.rsqrt(a)
        for p in points:
            y = at(b, p)
            assert max(0, y-b.e)**2*at(a, p) <= c.S**3 <= (y+b.e)**2*at(a, p)
    print('PASS   fixed-point diagnostics, 3040 products and 76 inverse roots')


def mutations():
    a = v.read('comparison', v.OLD) | v.read('angular', v.KERNEL)
    r = v.read('radial', v.NEW)
    m = v.matrices(a)
    reject('wrong hash', lambda: v.read('radial', '0'*64))
    reject('nonpositive interior', lambda: v.unit([1, -5, 5], 'interior'))
    reject('zero at a shared endpoint', lambda: v.unit([1, -4, 4], 'boundary'))
    reject('negative tail', lambda: v.ray([1, 0, -1], 0, 'tail'))
    b = deepcopy(a)
    b['blocks'][11][1] = -1
    reject('indefinite harmonic block', lambda: v.matrices(b))
    d = dict(r, dimension=50)
    reject('wrong dimension', lambda: v.candidate(d, a, m))
    d = deepcopy(r)
    d['delta'][1:] = [-x for x in d['delta'][1:]]
    reject('reversed Fourier sign', lambda: v.candidate(d, a, m))
    d = deepcopy(r)
    d['seed'] = [1, 0, 0, 0]
    reject('erased origin vector', lambda: v.candidate(d, a, m))
    b = deepcopy(a)
    b['factors'][0] = [1, -1]
    reject('wrong Fourier factor', lambda: v.prior_pair(b))
    _, end, _, bound, parity, k = a['paid'][0]
    g = v.gegenbauer(70)
    v.cap(k, parity, Q(end), bound, g)
    reject('off-by-one spherical-code bound', lambda: v.cap(k, parity, Q(end), bound-1, g))
    reject('reversed cost ordering', lambda: v.prices(Q(2), Q(1), Q(3)))
    positive = [[[Q(int(i == j == k == 0)) for k in range(30)]
                 for j in range(3)] for i in range(3)]
    reject('positive cyclic form', lambda: c.prove(positive))
    print('PASS   12 negative controls')


if __name__ == '__main__':
    arithmetic()
    mutations()
