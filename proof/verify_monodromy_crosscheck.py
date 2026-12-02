"""Independent initial coefficients and a second certified continuation run.

The transfer step is shared with verify_monodromy.py. The base point, precision,
Taylor order, normalization and method of counting paths differ.
"""

import itertools
import math
from functools import reduce
from pathlib import Path
import json

from flint import acb, acb_mat, arb, fmpz_poly
import verify_monodromy as continuation


def wedge_counts(nmax):
    state = {(1, 0): 1}
    counts = [1]
    for _ in range(nmax):
        nxt = {}
        for (c, d), count in state.items():
            for a, b, weight in (
                (c+1, d, 3 if not d else 1), (c-1, d, 3 if not d else 1),
                (c, d+1, 2 if not d else 1), (c, d-1, 1),
            ):
                if 0 <= b < a:
                    nxt[a,b] = nxt.get((a,b), 0) + weight*count
        state = nxt
        counts.append(sum(count for (c,d),count in state.items() if d == 0))
    return counts


def direct(n):
    result = 0
    for ups in itertools.combinations(range(2*n), n):
        up = set(ups)
        heights = [0]
        for i in range(2*n):
            heights.append(heights[-1]+(1 if i in up else -1))
        if min(heights) < 0:
            continue
        matches = sum(heights[i] == heights[-i-1] and heights[i+1] == heights[-i-2]
                      for i in range(n))
        result += 3**matches
    return result


def independent_jet():
    count = 175
    counts = wedge_counts(count)
    assert counts[:9] == [direct(n) for n in range(9)]
    data = json.loads(Path(__file__).with_name('operator.json').read_text())
    operator = [[sum(v*3**j for j,v in enumerate(row)) for row in block] for block in data]
    in_z = [fmpz_poly(block) for block in operator]
    in_s = [fmpz_poly([sum(row[j] for row in block) for j in range(19)]) for block in data]
    assert [p.degree() for p in in_z] == [18, 23, 24, 25, 26, 27]
    assert reduce(lambda p,q: p.gcd(q), in_z) == 32
    assert [p.degree() for p in in_s] == [17, 18, 18, 18, 18, 18]
    assert reduce(lambda p,q: p.gcd(q), in_s) == 1
    for n in range(count-4):
        total = sum(coef*math.perm(n-d+i,i)*counts[n-d+i]
                    for i,block in enumerate(operator)
                    for d,coef in enumerate(block) if d <= n)
        assert total == 0
    print('Direct Dyck enumeration through 8, wedge counts through 175, ODE checks through 170',
          flush=True)
    z = acb(continuation.BASE)
    jets = []
    for j in range(5):
        # Horner scheme yields y^(j)/j!, followed by the jet normalization.
        value = acb(0)
        for n in range(count, j-1, -1):
            value = value*z + math.comb(n,j)*counts[n]
        normalization = continuation.SCALE**j
        value *= normalization
        bound = (arb(12)**(count+1) * math.comb(count+1,j)
                 * abs(z)**(count+1-j) * normalization)
        ratio = 12*abs(z)*(count+2)/(count+2-j)
        assert ratio < arb(1)/2
        bound *= 2
        jets.append([value+acb(arb(0,bound.upper()),arb(0,bound.upper()))])
    return acb_mat(jets)


if __name__ == '__main__':
    continuation.BASE = 3j/128
    continuation.SCALE = 1/16
    continuation.ORDER = 112
    continuation.PRECISION = 308
    continuation.initial_jet = independent_jet
    continuation.main()
