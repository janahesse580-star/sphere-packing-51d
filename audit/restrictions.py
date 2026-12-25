"""Optional priority check, independent of verify.py.

Compute the objective in dimension 51 from fixed, publicly posted functions.
This does not certify the parent bounds or search over different functions.
"""
import argparse
import csv
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial, isqrt, prod
from pathlib import Path
from urllib.request import urlopen
import json
import time

if not __debug__:
    raise SystemExit('Enable assertions')
ROOT = Path(__file__).resolve().parents[1]
BASE = ('https://raw.githubusercontent.com/alexlegeartis/SpherePackings/'
        '98b7a811b7d90c672592afa1bf0e49ee647305c8/'
        'research/two_shells_20261225/certificates/')
HASH = '198bcd9b5832482192d30a5fc18cb1ae8bea419dc2f145fba78ef21e567aca20'
TARGET = 137005915158352377127049796865432314639


def zero(p, d):
    # Restricted Fourier value at zero from physical integration, the
    # complementary marginal, and the beta-moment recurrence.
    def integrated(v, k):
        moment = Q(1)
        total = 0
        for i in range(len(v)):
            total += moment*sum(comb(j, i)*a for j, a in enumerate(v) if j >= i)
            moment *= Q(-2*(k+2*i), d+2*i)
        return total
    x, y, b = Q(0), Q(1), 0
    for j, a in enumerate(p):
        b += a*y
        x, y = y, ((d-102)*y+2*j*x)/(d+2*j)
    assert b == integrated(p, 51) == integrated([a*(-1)**i for i, a in enumerate(p)], d-51)
    assert b > 0
    return b


def mean(c, d):
    # Compare the connection coefficients with monomial integration on S^50.
    total = 0
    for j in range(0, len(c), 2):
        a = [Q(0)]*(j+1)
        a[j] = 1
        for i in range(j-2, -1, -2):
            a[i] = -a[i+2]*Q((i+1)*(i+2), (j-i)*(j+i+d-2))
        m = Q(0)
        for i in range(j, -1, -2):
            m = a[i]+m*Q(i+1, 51+i)
        m /= sum(a)
        assert m == prod(Q((i+1)*(d-51+i), (51+i)*(d-1+i)) for i in range(0, j, 2))
        total += m*c[j]
    assert total >= 1
    return total


def price(s, t):
    assert min(s, t) > 0
    lo = hi = Q(0)
    for p in (2, 3):
        a = sum(Q(4*(-1)**k, (2*k+1)*p**(2*k+1)) for k in range(100))
        lo += a
        hi += a+Q(4, 201*p**201)
    assert 3 < lo < hi < 4
    sq = (s/2)**51*(10**45*t*2*factorial(26)/factorial(52))**2
    b = isqrt(sq//hi)
    assert hi*b*b < sq < lo*(b+1)**2
    return b


def check(local):
    p = ROOT/'data/restrictions.csv'
    assert sha256(p.read_bytes()).hexdigest() == HASH
    with p.open(encoding='utf8', newline='') as f:
        rows = list(csv.DictReader(f))
    assert [int(x['parent']) for x in rows] == list(range(52, 97))
    values = []
    for row in rows:
        d = int(row['parent'])
        name = f'd{d}.json'
        if local:
            raw = (local/name).read_bytes()
        else:
            with urlopen(BASE+name, timeout=60) as response:
                raw = response.read(int(row['bytes'])+1)
            time.sleep(0.35)
        assert len(raw) == int(row['bytes']) and sha256(raw).hexdigest() == row['sha256']
        r = json.loads(raw)
        assert set(r) == {'dimension', 's0', 'C', 'count_cost', 'gegenbauer', 'laguerre', 'knots', 'phi'}
        assert r['dimension'] == d and Q(r['count_cost']) == 0
        c, p = list(map(Q, r['gegenbauer'])), list(map(Q, r['laguerre']))
        assert min(c) >= 0 and c[0] == 1
        s, cost = Q(r['s0']), Q(r['C'])
        assert cost > 0
        j, m = zero(p, d), mean(c, d)
        fixed = price(s, (sum(p)+cost)/j)
        tight = price(s, (sum(p)+cost/m)/j)
        assert fixed == int(row['fixed_51_floor_e45'])
        assert tight == int(row['recentered_51_floor_e45'])
        assert fixed >= tight > TARGET
        values.append((tight, d))
        print('PASS', d, 'to 51', tight, flush=True)
    best, parent = min(values)
    print('PASS   45 restrictions. Minimum lower numerator', best, 'from', parent)
    print('       separation in units of 10^-45', best-TARGET)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--local', type=Path)
    source.add_argument('--fetch', action='store_true')
    check(parser.parse_args().local)
