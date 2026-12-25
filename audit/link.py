"""Link the exact finite verifier to the checked Lean source constants.

This is a cross-check of two representations. It is not a Lean parser and
does not replace compiling the theorems or checking an export.
"""
from fractions import Fraction as Q
import hashlib
import json
from math import gcd
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit('Assertions required')
D = Path(__file__).resolve().parents[1]
F = D / 'formal'
sys.path.insert(0, str(D))
import verify as v


def source(path):
    return (F / (path+'.lean')).read_text(encoding='utf8')


def ints(s):
    return [int(x, 0) for x in re.findall(r'-?(?:0x[0-9A-Fa-f]+|\d+)', s)]


def field(s, name):
    m = re.search(r'^\s*(?:def )?'+name+r'(?: : [^=\n]+)?\s*:=\s*', s, re.M)
    assert m, name
    return s[m.end():]


def rat(s, name):
    n, d = ints(field(s, name).split('⟩', 1)[0])
    assert d > 0
    return Q(n, d)


def seq(s, name):
    w = field(s, name)
    assert w.startswith('[')
    return ints(w.split(']', 1)[0])


def rows(ms, g, path, q, z, gain):
    s = source(path)
    assert rat(s, 'gain')*q*q == gain
    assert [rat(s, 'c'+u)/q**2 for u in 'xyz'] == z
    cost = v.schur(ms[0], z)
    assert rat(s, 'charge') == cost*q*q
    den = int(field(s, 'den').splitlines()[0])
    groups = field(s, 'rows').split('den :=', 1)[0].strip().split('],')
    assert len(groups) == 30 and den > 0
    coeff = [1]
    for j, (group, m) in enumerate(zip(groups, ms, strict=True)):
        # Recompute the integer zonal recurrence (GramOps and IntegerStep).
        poly = [0]*(j+1)
        for k, a in enumerate(coeff):
            if 2*k <= j:
                poly[j-2*k] = a
        scale = sum(poly)
        assert scale > 0 and poly == v.scale(g[j], scale)
        nxt = [0]*(len(coeff)+1)
        t = 49+2*j
        for k, a in enumerate(coeff):
            h = max(0, j-2*k)
            if 2*k <= j:
                nxt[k] += a*(t-2*k)**2
            nxt[k+1] += a*h*(4*k+h-1+51-2*t)
        coeff = nxt
        factors = [ints(row) for row in re.findall('⟨([^⟩]+)⟩', group)]
        assert len(factors) == 3 and all(len(b) == 5 and b[0] >= 0 for b in factors)
        for u in range(4):
            for w in range(4):
                if u and w:
                    target = m[u-1][w-1]
                elif j:
                    target = 0
                elif u or w:
                    target = z[max(u, w)-1]
                else:
                    target = cost
                actual = sum(b[0]*b[1+u]*b[1+w] for b in factors)
                assert Q(actual*scale, den)/q**2 == target, (path, j, u, w)
    for i, x in enumerate('xyz'):
        for k in range(i, 3):
            w = ints(field(s, x+'xyz'[k]).split('⟩', 1)[0])
            assert len(w) == 31 and w[-1] > 0
            for h in range(30):
                value = sum(m[i][k]*g[j][h] for j, m in enumerate(ms) if h <= j)
                assert Q(w[h], w[-1])/q**2 == value
    print('PASS  ', path, '30 extended Gram blocks and six angular polynomials')
    return cost


def check():
    data = v.read('angular', v.KERNEL)
    g = v.gegenbauer(70)
    q, ms = Q(data['q']), v.matrices(data)
    new, old = v.read('radial', v.NEW), v.read('comparison', v.OLD)
    t = Q(new['gain'])
    z = v.scale(v.unpack(new['seed']), 1/q)
    s = rows(ms, g, 'PackingM/Matrix51', q, z, t)
    z0 = v.unpack(old['prior_vector'])
    s0 = rows(ms, g, 'PackingStudy/Matrix51', q, z0, Q(1))
    a = source('PackingM/Radial51')
    den = int(field(a, 'den').splitlines()[0])
    delta = v.unpack(new['delta'])
    p = v.fourier(delta)
    b = v.fourier([(-1)**j*c for j, c in enumerate(delta)])
    assert seq(a, 'ac') == v.scale(p, den)
    assert seq(a, 'bc') == v.scale(b, den)
    assert [rat(a, j+'₀') for j in 'ABS'] == [p[0], b[0], t*s]
    e = source('MPlus/D51')
    assert rat(e, 'factor') == Q(new['shrink'])
    assert rat(e, 'expense') == t*s*Q(new['shrink'])**2
    print('PASS   232 candidate coefficients, gain, origin entries, shrink and cost')
    a, c = source('PackingStudy/Fourier51'), source('PackingStudy/Earlier51')
    den = int(field(a, 'den').splitlines()[0], 0)
    p, b = v.prior_pair(old)
    assert seq(a, 'ac') == v.scale(p, den)
    assert seq(a, 'full') == v.scale(b, den)
    assert [rat(a, 'orig'), rat(a, 'fourierOrigin')] == [p[0], b[0]]
    assert rat(c, 'sourceCharge') == Q(old['prior_origin']) and rat(c, 'S') == s0
    print('PASS   144 previous coefficients and both previous origin costs')
    a = source('PackingStudy/ShellData51')
    cap = '\n'.join(source('PackingStudy/Caps51_0'+str(i)) for i in range(5))
    fees = source('PackingStudy/Allowance51')
    pts = [rat(a, 'pt'+str(i)) for i in range(21)]
    assert pts[:2] == [22, Q(418, 13)] and all(a < b for a, b in zip(pts, pts[1:]))
    budget = Q(0)
    for l, r, h, count, parity, k in old['paid']:
        i = pts.index(Q(l))
        assert pts[i+1] == Q(r) and rat(a, 'y'+str(i)) == Q(h)
        assert field(fees, 'fees'+str(i)).startswith(f'({count}, y{i})')
        m = re.search(r'theorem ok(\d+) : CodeBound 51 f\1.s.val '+str(count)+r' :=', cap)
        assert m
        u = cap.split('def f'+m[1]+' : Barrier where', 1)[1].split('theorem ok', 1)[0]
        assert rat(u, 's') == 1-11/Q(r) and int(field(u, 'b').splitlines()[0]) == parity
        coeff = seq(u, 'k')
        divisor = gcd(*coeff)*(1 if coeff[-1] > 0 else -1)
        assert coeff == v.scale(k, divisor)
        budget += Q(h)*count
    assert rat(a, 'budget') == budget
    print('PASS   11 exact charged shells, cap polynomials, code bounds and total')
    vendor = json.loads((F/'vendor.json').read_bytes())
    for f, sha in vendor['upstream_sha256'].items():
        path = f+'-CohnElkies' if f in ('NOTICE', 'LICENSE') else f
        assert hashlib.sha256((F/path).read_bytes()).hexdigest() == sha, path
    print('PASS   vendored source and notices')


if __name__ == '__main__':
    check()
