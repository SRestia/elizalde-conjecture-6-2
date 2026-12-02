"""Certified continuation for the s=3 Dyck equation, using complex Arb balls."""

import json
import math
from functools import lru_cache
from itertools import product
from pathlib import Path

from flint import acb, acb_mat, acb_poly, arb, ctx, fmpz_mpoly_ctx


SCALE = 1 / 8
BASE = 1j / 32
ORDER = 108
PRECISION = 280


def coefficients():
    data = json.loads(Path(__file__).with_name("operator.json").read_text())
    ring = fmpz_mpoly_ctx.get(("s", "z"))
    operators = [
        ring.from_dict({(j, d): c for d, row in enumerate(entries)
                        for j, c in enumerate(row) if c})
        for entries in data
    ]
    common = operators[0]
    for coefficient in operators[1:]:
        common = common.gcd(coefficient)
    assert common == 1
    assert operators[5].degrees() == (18, 27)
    return [acb_poly([sum(c * 3**j for j, c in enumerate(row)) for row in entries])
            for entries in data]


def identity():
    return acb_mat([[int(i == j) for j in range(5)] for i in range(5)])


def initial_jet():
    count = 160
    paths = {(0, 0): 1}
    total = [1]
    for _ in range(count):
        following = {}
        for (x, y), value in paths.items():
            for a, b in product((-1, 1), repeat=2):
                u, v = x + a, y + b
                if u >= 0 and v >= 0:
                    weight = 3 if x == y and a == b else 1
                    following[u, v] = following.get((u, v), 0) + weight * value
        paths = following
        total.append(sum(v for (x, y), v in paths.items() if x == y))
    jets = []
    point = acb(BASE)
    for j in range(5):
        val = sum(acb(c * math.comb(n, j)) * point**(n-j) * SCALE**j
                  for n, c in enumerate(total) if n >= j)
        # Each coefficient is at most 12^n. Bound the geometric ratio of
        # successive omitted terms, including their binomial factors.
        n = count + 1
        ratio = 12*abs(point) * (n+1)/(n+1-j)
        err = (arb(12)**n * math.comb(n, j) * abs(point)**(n-j)
               * SCALE**j / (1-ratio))
        assert ratio < 1
        jets.append([val + acb(arb(0, err.upper()), arb(0, err.upper()))])
    return acb_mat(jets)


def local_matrix(polys, center, delta):
    # t=(z-center)/(2 delta), so the target lies at t=1/2.
    step = acb(2*delta)
    affine = acb_poly([acb(center), step])
    q = [p(affine) * step**(5-i) for i, p in enumerate(polys)]
    lead = q[5][0]
    if lead.contains(0):
        raise ArithmeticError("The expansion center may be singular")
    rows = [[z/lead for z in poly] for poly in q]
    margin = sum(z.abs_upper() for z in rows[5][1:])
    # The recurrence for c_(n+5) has derivative factorial ratio bounded
    # by (n+1)^(-(5-i)). Impose this for all n+5 >= ORDER.
    margin += sum(sum(z.abs_upper() for z in row) / (ORDER-4)**(5-i)
                  for i, row in enumerate(rows[:5]))
    if not margin < arb(7)/8:
        return None
    lag_count = max(len(row)-1+5-i for i, row in enumerate(rows))
    entries = [(h, [(i, row[h-5+i]) for i, row in enumerate(rows)
                    if 0 <= h-5+i < len(row)]) for h in range(1, lag_count+1)]
    series = [[(step/SCALE)**i if i == j else acb(0) for j in range(5)]
              for i in range(5)]
    for m in range(5, ORDER):
        current = [acb(0) for _ in range(5)]
        for h, terms in entries[:m]:
            k = m-h
            factor = sum(a * math.perm(k, i) for i, a in terms if k >= i)
            for j in range(5):
                current[j] += factor*series[k][j]
        den = -math.perm(m, 5)
        series.append([v/den for v in current])
    # The recurrence is a contraction in the supremum norm on the tail.
    # The last lag_count computed coefficients bound every omitted coefficient.
    last = [max(row[j].abs_upper() for row in series[-lag_count:]) for j in range(5)]
    at_end = []
    for i in range(5):
        scale = (SCALE/step)**i
        factors = [arb(math.comb(m, i)) * arb(2)**(i-m) for m in range(i, ORDER)]
        values = []
        for j in range(5):
            val = scale * sum(f*series[m][j] for m, f in enumerate(factors, i))
            err = (scale.abs_upper() * last[j] * 3 * math.comb(ORDER, i)
                   * arb(2)**(i-ORDER))
            values.append(val + acb(arb(0, err.upper()), arb(0, err.upper())))
        at_end.append(values)
    return acb_mat(at_end)


def main():
    ctx.prec = PRECISION
    polys = coefficients()
    start = initial_jet()

    @lru_cache(maxsize=None)
    def segment(x, y):
        if x == y:
            return identity()
        m = local_matrix(polys, x, y-x)
        if m is not None:
            return m
        mid = (x+y)/2
        if mid == x or mid == y:
            raise ArithmeticError("Subdivision cannot advance")
        first = segment(x, mid)
        return segment(mid, y) * first

    def follow(points):
        total = identity()
        for x, y in zip(points, points[1:]):
            total = segment(x, y) * total
        return total

    def based_loop(x):
        r, y = 1/64, 3/32
        pt = complex(x, r)
        stem = follow([BASE, complex(0, y), complex(x, y), pt])
        square = follow([pt, pt-r, complex(x-r,-r), complex(x+r,-r), pt+r, pt])
        return stem.solve(square*stem)

    loops = {}
    for x in (0, -1/4, 1/4, -13/32):
        loops[x] = based_loop(x)
        print("Certified loop", x, "evaluations", segment.cache_info().misses, flush=True)
    words = [(), (-1/4, 0), (1/4, 0), (-1/4, 1/4), (1/4, -13/32)]
    columns = []
    for word in words:
        v = start
        for x in word:
            v = loops[x]*v
        columns.append([v[i, 0] for i in range(5)])
    det = acb_mat(columns).det()
    print("Determinant for five continued jets:", det)
    assert not det.contains(0)


if __name__ == "__main__":
    main()
