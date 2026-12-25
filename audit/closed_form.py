"""Check the value of a published closed-form comparison for every 1 < R < 2.

This bounds a formula *from below*. It neither proves the formula as an
upper bound nor contributes an assumption to the new density theorem.
See docs/closed-form.md for the identities and the Levenshtein endpoints.
"""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise SystemExit('Use Python with assertions enabled')

# The largest zero of the normalized Jacobi polynomial P_7^(25,25).
LO, HI = Q(46637378, 10**8), Q(46637379, 10**8)
HALF = Q(1, 2)
THRESHOLD = Q(2, 10**7)


def jacobi(x, n):
    """Normalized at 1. The sign sequence locates the largest zero."""
    v = [Q(1), x]
    for j in range(1, n):
        v.append(((2*j+51)*x*v[j] - j*v[j-1]) / (j+51))
    return v[:n+1]


def endpoint(k):
    return 2*comb(50+k, k)


def floor_on(a, b):
    assert 1 <= a < b <= 2
    # R -> cos(theta(R)) is increasing. Each listed endpoint is
    # justified afresh by the signs of consecutive Jacobi polynomials.
    v = max(a/2, 1-1/(2*a*a))
    k = 0
    for x in jacobi(v, 22)[1:]:
        if x <= 0:
            break
        k += 1
    assert k >= 7
    t = 1 - (1-LO)/(a*a)
    j = jacobi(t, 7)[7] if t >= HI else Q(0)
    assert j >= 0
    # Drop p_A. In the remaining contribution the two square roots
    # cancel. In the uncorrected term sqrt((1-s)/2) > 1/2.
    base = endpoint(7)*((1-HI)/2)**25
    volume_ratio = Q(51*comb(50, 25), 2**51)
    kernel = volume_ratio*Q(50, 48)*((1+t)/2)**26*j*j
    return base*(HALF/b**51 + endpoint(k)*kernel/b**50)


def check():
    assert 0 < LO < HI < HALF
    assert min(jacobi(LO, 6)) > 0 > jacobi(LO, 7)[7]
    assert min(jacobi(HI, 7)) > 0
    assert min(jacobi(HALF, 7)) > 0 > jacobi(HALF, 8)[8]
    assert endpoint(7) == 528771672
    assert THRESHOLD > Q('1.37012082e-7')
    todo = [(Q(1), Q(2), 0)]
    bounds = []
    depth = 0
    while todo:
        a, b, h = todo.pop()
        lower = floor_on(a, b)
        if lower > THRESHOLD:
            depth = max(depth, h)
            bounds.append(lower)
        else:
            assert h < 18, ('unresolved', a, b)
            mid = (a+b)/2
            todo.extend([(mid, b, h+1), (a, mid, h+1)])
    print('PASS   k = 7, root bracket', LO, HI)
    print('PASS   radius intervals', len(bounds), 'maximum depth', depth)
    print('       least lower endpoint rounded down in units of 10^-15', int(min(bounds)*10**15))
    print('PASS   the specified closed-form objective exceeds 2e-7 for every 1 < R < 2')


if __name__ == '__main__':
    check()
