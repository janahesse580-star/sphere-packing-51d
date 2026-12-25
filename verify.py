"""Exact arithmetic for the dimension-51 certificate. Python 3.11+, standard library.

Run without arguments for all checks, including an adaptive cyclic sign proof.
All polynomials are in ascending powers. Vector records have a positive common
denominator in position zero. No trusted optimization or proof logs are used.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path
import argparse
import hashlib
import json
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions")
sys.set_int_max_str_digits(100000)
DATA = Path(__file__).resolve().parent / 'data'
NEW = 'b5504aae155b90dbe18e9250c0166d48fad44291f5ffff740a1d4f347ef80583'
KERNEL = '7cc4d663094d2aee4eaca84704a08502f5aa751a1cca26f523672b65711c9395'
OLD = '6a3dc95b0423ff063f40756b03d18828866cb08a07e9a0593c97c0e0ecbfca7c'
D = 22
L = Q(132, 13)
POWERS = (6, 10, 14)
GRID = 10**45
TARGET = 137005915158352377127049796865432314639


def read(name, sha):
    raw = (DATA / (name + '.json')).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha, name + ' hash'
    return json.loads(raw)


def unpack(v):
    assert all(type(i) is int for i in v) and v[0] > 0
    return [Q(i, v[0]) for i in v[1:]]


def scale(a, x):
    return [t*x for t in a]


def add(a, b):
    n = max(len(a), len(b))
    return [x+y for x, y in zip(a+[0]*(n-len(a)), b+[0]*(n-len(b)))]


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out


def affine(a, x, w):
    """Coefficients of a(x+w*t), including the case of a negative w."""
    powers = [x**j for j in range(len(a))]
    return [w**i*sum(c*comb(j, i)*powers[j-i] for j, c in enumerate(a) if j >= i)
            for i in range(len(a))]


def primitive(a):
    d = lcm(*(v.denominator for v in a))
    b = [v.numerator*(d//v.denominator) for v in a]
    g = gcd(*b)
    assert g > 0
    return [v//g for v in b]


def unit(a, name):
    """Strict positivity on [0,1] by dyadic subdivision and partial sums."""
    work = [(primitive(a), 0)]
    count = deep = 0
    while work:
        b, depth = work.pop()
        assert b[0] > 0 and sum(b) > 0, name + ' endpoint'
        total = 0
        for v in b:
            total += v
            if total < 0:
                break
        if total > 0:
            count += 1
            deep = max(deep, depth)
            continue
        assert depth < 100 and count < 200000, name + ' unresolved'
        left = [v << (len(b)-1-i) for i, v in enumerate(b)]
        right = left[:]
        # Taylor shift by 1 in place, with no factorial denominators.
        for start in range(len(b)-2, -1, -1):
            for j in range(start, len(b)-1):
                right[j] += right[j+1]
        work.extend([(left, depth+1), (right, depth+1)])
    return count, deep


def ray(a, x, name):
    b = primitive(a)
    assert b[-1] > 0
    end = max(128, int(x)+1)
    while end <= 4096:
        t = affine(b, end, 1)
        if min(t) >= 0 and t[0] > 0:
            return (*unit(affine(b, x, end-x), name), end)
        end *= 2
    raise AssertionError('no tail certificate for ' + name)


def det(a):
    if not a:
        return 1
    return sum((-1)**j*c*det([v[:j]+v[j+1:] for v in a[1:]])
               for j, c in enumerate(a[0]))


def psd(a):
    assert a == [list(v) for v in zip(*a, strict=True)]
    for k in range(1, len(a)+1):
        for rows in combinations(range(len(a)), k):
            assert det([[a[i][j] for j in rows] for i in rows]) >= 0, 'negative principal minor'


def matrices(angular_data):
    blocks = []
    for v in angular_data['blocks']:
        a, b, c, d, e, f = unpack(v)
        m = [[a, b, c], [b, d, e], [c, e, f]]
        psd(m)
        blocks.append(m)
    assert len(blocks) == 30 and det(blocks[0]) > 0
    return blocks


def schur(m, z):
    a = [[0, *z]] + [[b, *r] for r, b in zip(m, z, strict=True)]
    s = -det(a)/det(m)
    a[0][0] = s
    assert det(a) == 0 and s > 0
    psd(a)
    return s


def gegenbauer(n):
    """Zonal polynomials in dimension 51, normalized at 1."""
    g = [[Q(1)], [Q(0), Q(1)]]
    for j in range(1, n):
        g.append(scale(add([0]+scale(g[-1], 2*j+49), scale(g[-2], -j)), Q(1, j+49)))
    assert all(sum(a) == 1 for a in g)
    return g


def angular(blocks, g):
    """Check all six tensor Bernstein controls on [-1,1/2]."""
    def entry(i, j):
        s = [0]*30
        for k, m in enumerate(blocks):
            s = add(s, scale(g[k], m[i][j]))
        return s
    a = [[entry(i, j) for j in range(3)] for i in range(3)]
    evidence = []
    for u in range(3):
        for v in range(u, 3):
            b = [0]*30
            for i in range(u+1):
                for j in range(v+1):
                    w = Q(comb(u, i)*comb(v, j), comb(2, i)*comb(2, j))
                    b = add(b, scale(a[i][j], -w))
            evidence.append(unit(affine(b, -1, Q(3, 2)), 'angular control'))
    print('PASS   30 PSD blocks and six exterior signs', evidence, flush=True)
    return a


def correction(blocks, z):
    w = [Q(0)]*29
    for i, p in enumerate(POWERS):
        w[p] -= 2*z[i]
        for j, r in enumerate(POWERS):
            w[p+r] -= sum(m[i][j] for m in blocks)
    assert not any(w[:6])
    unit(w[6:], 'reduced diagonal credit')
    return w


def fourier(delta):
    n = len(delta)
    assert n == 116
    return [Q((-4)**j, prod(51+2*i for i in range(j))) *
            sum(comb(i, j)*delta[i] for i in range(j, n)) for j in range(n)]


def exp_low(x, k):
    assert x >= 0
    a = [Q(1)]
    for j in range(1, k+1):
        a.append(a[-1]*x/j)
    return a


def contact(p, w, gain):
    # Since w >= 0, retaining positive Taylor terms gives a lower bound.
    credit = scale(affine(w, 1, -1), gain*sum(exp_low(D, 170)))
    return unit(add(mul(credit, exp_low(L, 120)), scale(affine(p, D, L), -1)),
                'contact')


def candidate(r, angular_data, blocks):
    assert r['dimension'] == 51 and r['contact'] == D
    delta = unpack(r['delta'])
    p = fourier(delta)
    q = fourier([(-1)**i*x for i, x in enumerate(delta)])
    assert q[0] > 0
    freq = ray(q, 0, 'frequency')
    tail = ray(scale(p, -1), D+L, 'spatial tail')
    gain, shrink = Q(r['gain']), Q(r['shrink'])
    z = scale(unpack(r['seed']), 1/Q(angular_data['q']))
    assert gain > 0 and 0 < shrink < 1 and len(z) == 3
    s = schur(blocks[0], z)
    z = scale(z, shrink)
    small = schur(blocks[0], z)
    assert small == s*shrink**2 < s
    interior = contact(p, correction(blocks, z), gain)
    print('PASS   degree 115, frequency, tail, contact', freq, tail, interior, flush=True)
    return (p[0]+gain*small)/q[0]


def prior_pair(old):
    # Rebuild the normalized frequency polynomial and Fourier-transform
    # every monomial. One common denominator avoids repeated rational gcds.
    a, den = [1], 1
    for t in old['factors']:
        c = unpack(t)
        if len(c) == 1:
            assert c[0] > 0
        else:
            assert len(c) == 2 and c[1] > 0 and c[0]**2 <= 4*c[1]
        a = mul(a, t)
        den *= t[0]
    assert len(a) == 72 and a[0] == den
    p = []
    for i in range(72):
        v, f = 0, 1
        for j in range(i, 72):
            v += (a[j]*comb(j, i)*f) << (71-j)
            f *= 51+2*j
        p.append(Q((-1)**i*v, den << (71-i)))
    return p, [Q(x, den) for x in a]


def cap(k, b, end, limit, g):
    """Compute rather than trust the expansion in normalized zonal polynomials."""
    assert b in (0, 1) and k[-1] and all(type(t) is int for t in k)
    s = 1-11/end
    a = mul([-s, 1], mul(k, k))
    if b:
        a = mul(a, [1, 1])
    total, weights = sum(a), []
    for i in range(len(a)-1, -1, -1):
        c = a[i]/g[i][i]
        assert isinstance(c, Q) and c >= 0
        weights.append(c)
        for j in range(i+1):
            a[j] -= c*g[i][j]
    assert not any(a) and sum(weights) == total and weights[-1] > 0
    assert total//weights[-1] == limit and type(limit) is int


def comparison(old, blocks, g):
    p, q = prior_pair(old)
    z = unpack(old['prior_vector'])
    minimum = schur(blocks[0], z)
    cost = Q(old['prior_origin'])
    assert cost-minimum == Q(1, 10**9)
    # Coefficientwise upper rounding is safe for the whole nonnegative x-axis.
    den = 1 << 1300
    upper = [-((-t*den)//1) for t in p]
    inner = contact([Q(a, den) for a in upper], correction(blocks, z), 1)
    prev, allowance = D+L, Q(0)
    counts = []
    for left, right, height, limit, b, k in old['paid']:
        x, y, h = map(Q, (left, right, height))
        assert prev <= x < y <= x+D and h > 0
        if prev < x:
            counts.append(unit(scale(affine(upper, prev, x-prev), -1), 'gap'))
        cap(k, b, y, limit, g)
        allowance += h*limit
        # x + (y-x)t parametrizes the paid shell. Multiply by the exponential.
        c = h*den*sum(exp_low(x, 360))
        a = add(scale(exp_low(y-x, 100), c), scale(affine(upper, x, y-x), -1))
        counts.append(unit(a, 'paid shell'))
        prev = y
    tail = ray(scale(upper, -1), prev, 'prior tail')
    assert len(old['paid']) == 11 and len(counts) == 19 and q[0] == 1
    print('PASS   previous contact, outside pieces, final ray', inner, counts, tail, flush=True)
    return (p[0]+allowance+cost)/q[0], (p[0]+allowance+minimum)/q[0]


def enclose(t):
    """Strict integer enclosure in steps of 10^-45 via Machin's formula."""
    def atan(p):
        v = sum(Q((-1)**i, (2*i+1)*p**(2*i+1)) for i in range(50))
        return v, v+Q(1, 101*p**101)
    a, b = atan(5)
    c, d = atan(239)
    lo, hi = 16*a-4*d, 16*b-4*c
    assert 3 < lo < hi < 4 and t > 0
    sq = (2*factorial(26)*t*GRID/factorial(52))**2 * D**51
    k = isqrt(sq//hi)
    assert k*k*hi < sq < (k+1)**2*lo
    return k, k+1


def prices(new, original, centered):
    assert 0 < new < centered < original
    n, o, c = map(enclose, (new, original, centered))
    assert n[1] == TARGET
    for cell, value, expected, tick in (
            (o, original, 137012081541418262802154527560750285407, 450061),
            (c, centered, 137012081445211842635690846711805600276, 450054)):
        assert cell[0] == expected > n[1]
        percent = 100*(value-new)/value
        assert tick < percent*10**8 < tick+1
        print('PASS   gap >', cell[0]-n[1], '* 10^-45, percent in',
              (tick, tick+1), '* 10^-8')
    print('PASS   open cells, units 10^-45')
    for row, name in ((o, 'original'), (c, 'recentered'), (n, 'candidate')):
        print('       ', name.ljust(11), row)
    assert Q(n[1], GRID) < Q('1.37005915158353e-7') < Q('1.37012082e-7')


def run(skip_cube=False, bound_only=False):
    r, a = read('radial', NEW), read('angular', KERNEL)
    ms, g = matrices(a), gegenbauer(70)
    kernel = angular(ms, g)
    new = candidate(r, a, ms)
    if bound_only:
        assert enclose(new)[1] == TARGET
        print('PASS   candidate upper numerator', TARGET, 'denominator 10^45')
    else:
        prices(new, *comparison(read('comparison', OLD), ms, g))
    if skip_cube:
        print('PARTIAL   cyclic sign skipped. This run does not check all hypotheses.')
        return
    from cube import prove
    prove(kernel)
    print('PASS   all exact finite conditions for the dimension-51 upper bound' +
          ('' if bound_only else ' and comparisons'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-cube', action='store_true', help='partial check only')
    parser.add_argument('--bound-only', action='store_true', help='do not read comparator-only data')
    run(**vars(parser.parse_args()))
