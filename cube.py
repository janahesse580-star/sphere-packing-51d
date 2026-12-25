"""Independent cyclic inequality on the whole unit cube.

A jet represents a quadratic plus a uniform error on [-1,1]^3. Coefficients
and errors are integers in units of 1/S. No saved boxes or floating point.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import comb, isqrt
from time import monotonic

if not __debug__:
    raise SystemExit("Enable Python assertions")
BITS = 104
S = 1 << BITS
PAIRS = ((0, 1), (0, 2), (1, 2))
SIGNS = tuple((x, y, z, x*y, x*z, y*z) for x, y, z in product((-1, 1), repeat=3))
ZERO = (0,)*3


def up(x, y):
    """Ceiling of x*y/S for integer arguments."""
    return (x*y + S-1) >> BITS


class Jet:
    __slots__ = 'c', 'g', 'd', 'h', 'e'

    def __init__(self, c, g=ZERO, d=ZERO, h=ZERO, e=0):
        self.c = c             # constant
        self.g = g             # degree one
        self.d = d             # three squares
        self.h = h             # xy, xz, yz
        self.e = e             # unknown error, in the same units

    def __add__(self, b):
        return Jet(self.c+b.c, tuple(x+y for x, y in zip(self.g, b.g)),
                   tuple(x+y for x, y in zip(self.d, b.d)),
                   tuple(x+y for x, y in zip(self.h, b.h)), self.e+b.e)

    def __sub__(self, b):
        return Jet(self.c-b.c, tuple(x-y for x, y in zip(self.g, b.g)),
                   tuple(x-y for x, y in zip(self.d, b.d)),
                   tuple(x-y for x, y in zip(self.h, b.h)), self.e+b.e)

    def norm2(self):
        return sum(map(abs, self.d)) + sum(map(abs, self.h))

    def radius(self):
        return sum(map(abs, self.g)) + self.norm2() + self.e

    def __mul__(self, b):
        a = self
        u, v = a.c, b.c
        x, y = a.g, b.g
        g = tuple((u*j+v*i) >> BITS for i, j in zip(x, y))
        d = tuple((u*j+v*i+k*l) >> BITS for i, j, k, l in zip(a.d, b.d, x, y))
        h = tuple((u*b.h[k]+v*a.h[k]+x[i]*y[j]+x[j]*y[i]) >> BITS
                  for k, (i, j) in enumerate(PAIRS))
        # Bound constants times errors and every omitted cross term.
        # Each retained coefficient was rounded down once (10 in all).
        l1, l2 = sum(map(abs, x)), sum(map(abs, y))
        h1, h2 = a.norm2()+a.e, b.norm2()+b.e
        err = abs(u)*b.e + abs(v)*a.e + l1*h2 + h1*(l2+h2)
        return Jet((u*v) >> BITS, g, d, h, 10+up(err, 1))

    def upper(self):
        # Bound squares first. A multi-affine polynomial attains a maximum
        # at a vertex even when its linear and mixed coefficients differ in sign.
        a, b, c = self.g
        d, e, f = self.h
        corner = max(a*x+b*y+c*z+d*xy+e*xz+f*yz for x,y,z,xy,xz,yz in SIGNS)
        return self.c+self.e+corner+sum(max(0, t) for t in self.d)


ONE = Jet(S)
HALF = Jet(S//2)
SPAN = Jet(6*S//13, e=1)


def compose(x, f0, f1, f2, m3):
    """Taylor at x.c/S. fj includes coefficient error, m3 bounds |f'''|/6."""
    delta = Jet(0, x.g, x.d, x.h, x.e)
    y = (f2*delta + f1)*delta + f0
    radius = x.radius()
    y.e += up(up(up(m3, radius), radius), radius)
    return y


def rsqrt(x):
    # The true argument is a normalized squared side in [1,19/13].
    c = x.c
    assert c >= S
    f0 = isqrt(S**3//c)
    f1 = -isqrt(S**5//(4*c**3))
    f2 = isqrt(9*S**7//(64*c**5))
    return compose(x, Jet(f0, e=1), Jet(f1, e=1), Jet(f2, e=1), 5*S//16)


def fourth(x):
    y = x*x
    return y*y


def evaluator(kernel):
    # A positive common rescaling of the cyclic sum improves readability
    # of the residual. Polynomial coefficients remain exact until tabulation.
    @lru_cache(maxsize=None)
    def translated(w, i, j):
        a = [Fraction(0) for _ in range(30)]
        for u in range(i, 3):
            for v in range(j, 3):
                factor = (1 << 64)*comb(u, i)*comb(v, j)*w**(u-i+v-j)
                if factor:
                    for k, value in enumerate(kernel[u][v]):
                        a[k] += value*factor
        return a

    @lru_cache(maxsize=None)
    def coefficients(w, i, j, panel):
        # Translate to panel/32 exactly. Round each coefficient once.
        a = translated(w, i, j)
        center = Fraction(panel, 32)
        powers = [center**k for k in range(30)]
        b = [sum(a[t]*comb(t, k)*powers[t-k] for t in range(k, 30)) for k in range(30)]
        c = [x*S//1 for x in b]
        return [(c[k], (abs(c[k])+1)*comb(k, 3)) for k in range(29, -1, -1)]

    def polynomial(angle, w, i, j):
        panel = (angle.c+S//64)//(S//32)
        assert 0 <= panel <= 32
        delta = angle.c - panel*(S//32)
        r = abs(delta)
        extent = r+angle.radius()
        a = b = c = ea = eb = ec = m3 = 0
        # Joint Horner recurrence for value, derivative and half the
        # second derivative. Track each fixed-point rounding arithmetically.
        for k, (v, majorant) in enumerate(coefficients(w, i, j, panel)):
            c, b, a = ((c*delta) >> BITS)+b, ((b*delta) >> BITS)+a, ((a*delta) >> BITS)+v
            ec, eb, ea = up(ec, r)+eb+1, up(eb, r)+ea+1, up(ea, r)+2
            if k < 27:  # descending degrees 29,...,3
                m3 = up(m3, extent)+majorant
        return compose(angle, Jet(a, e=ea), Jet(b, e=eb), Jet(c, e=ec), m3)

    def form(t, x, y):
        w = int(min(x.c, y.c) > S//2)
        if w:
            x, y = x-ONE, y-ONE
        s, p = x+y, x*y
        def m(i, j):
            return polynomial(t, w, i, j)
        return (m(0, 0) + m(0, 1)*s + m(1, 1)*p + m(0, 2)*(x*x+y*y)
                + m(1, 2)*(s*p) + m(2, 2)*(p*p))

    def value(box):
        def variable(i):
            a, b = box[i]
            assert (a+b) % 2 == 0
            return Jet((a+b)//2, tuple((b-a)//2 if j == i else 0 for j in range(3)))
        r, v, w = map(variable, range(3))
        s = r*v
        t = s*w
        a, b, c = (ONE + (ONE-u)*SPAN for u in (r, s, t))
        x, y, z = map(rsqrt, (a, b, c))
        A = (b+c-a)*y*z*HALF
        B = (a+c-b)*x*z*HALF
        C = (a+b-c)*x*y*HALF
        R, U, V = map(fourth, (r, s, t))
        v6, w6 = fourth(v)*(v*v), fourth(w)*(w*w)
        return form(C, R, U) + w6*(form(B, R, V) + v6*form(A, U, V))
    return value


def prove(kernel):
    start = monotonic()
    evaluate = evaluator(kernel)
    todo = [(((0, S),)*3, 0)]
    best = None
    nodes = leaves = deep = 0
    while todo:
        box, depth = todo.pop()
        nodes += 1
        assert nodes <= 2000000 and depth < 100, 'unresolved cube'
        i = max(range(3), key=lambda j: box[j][1]-box[j][0])
        a, b = box[i]
        if b-a <= S//4:
            m = evaluate(box)
            upper = m.upper()
            if upper < 0:
                best = upper if best is None else max(best, upper)
                leaves += 1
                deep = max(deep, depth)
                if leaves % 5000 == 0:
                    print('       cyclic leaves', leaves, flush=True)
                continue
            assert m.c-m.e < 0, ('nonnegative center', box)
        assert (a+b) % 2 == 0 and b-a >= 4
        mid = (a+b)//2
        for interval in ((mid, b), (a, mid)):
            todo.append((box[:i]+(interval,)+box[i+1:], depth+1))
    assert nodes == 2*leaves-1 and best < 0
    print('PASS   cyclic cube, nodes, leaves, depth', nodes, leaves, deep)
    print('       unscaled upper numerator', best, 'denominator 2^'+str(BITS+64))
    print('       seconds (timing only)', round(monotonic()-start, 2), flush=True)
    return leaves, deep, best
