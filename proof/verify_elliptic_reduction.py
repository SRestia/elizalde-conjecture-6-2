"""Exact character projection and residue checks for elliptic-reduction.md.

Requires SymPy and the adjacent operator.json from PR 157354.
"""

import json
from collections import defaultdict
from math import factorial
from pathlib import Path

import sympy as sp


def check_reduction():
    c, h, w, u = sp.symbols("c h w u")
    s, y = 1 + c, 1 - w
    q = c * (1 - h) / s
    rad = w**2 - h**2
    p = rad - c**2 * y**2

    def swap(f):
        return f.subs(w, y)

    def identity(f):
        assert sp.cancel(f) == 0, f

    # Each object is represented by its even part and the coefficient of A.
    f = (s * c * y / p, s / p)
    e = (s * (h**2 - w**2 + c * w * y) / (h * p), s * (s * w - c) / (h * p))
    identity((f[0] * (-c * y) + f[1] * rad) - s)
    identity(f[0] - c * y * f[1])
    identity(e[0] - (w * f[0] - rad * f[1]) / h)
    identity(e[1] - (w * f[1] - f[0]) / h)

    def end_resolvent(obj):
        return (sp.cancel((1 + q * obj[0]) / (w - h)), q * obj[1] / (w - h))

    up, vp = end_resolvent(f), end_resolvent(e)
    # The even components are regular at w=h. Consequently f_0 and f_B
    # have no additional residue there.
    for even in (up[0], vp[0]):
        assert sp.cancel(p * even).as_numer_denom()[1].free_symbols.isdisjoint({w})

    def character(i, j):
        original = vp[i] * swap(f[j]) - e[i] * swap(up[j])
        exchanged = swap(vp[j]) * f[i] - swap(e[j]) * up[i]
        return sp.cancel((original + exchanged) / (2 * s))

    f0, fa, fb, fy = (character(i, j) for i, j in ((0, 0), (1, 0), (0, 1), (1, 1)))
    identity(swap(fa) - fb)
    identity(fy * rad * swap(rad) +
             q * s**2 * (1 - 2*w)**2 * (w+h) * (y+h) / (2*h*p*swap(p)))

    field = sp.QQ.frac_field(c, h)

    def poly(expr):
        return sp.Poly(expr, w, domain=field)

    # At p=0 on A=-cy, the denominator A-cy of F is nonzero.
    # In the component odd in B, the residue vanishes iff the simple
    # numerator vanishes modulo p.
    pole_cancel = sp.cancel(p * (fb - c * y * fy))
    numerator, denominator = pole_cancel.as_numer_denom()
    assert poly(denominator).gcd(poly(p)).degree() == 0
    assert poly(numerator).rem(poly(p)).is_zero

    # Compute the residue sum from the P part of the partial fraction expansion.
    pm, qm = poly(p), poly(swap(p))
    numerator = poly(sp.cancel(f0 * p * swap(p)))
    a = (numerator * sp.invert(qm, pm)).rem(pm)
    trace = sp.factor(a.nth(1) / pm.nth(2))
    expected_trace = -(c**2 - 2*c*h - 2*c + 1) / (2*h*(c-1)*(c**2+1))
    identity(trace - expected_trace)

    # A=w+O(1/w) at infinity. The numerator/denominator degrees of f_A
    # therefore determine the residue from their leading coefficients.
    num, den = (poly(a) for a in fa.as_numer_denom())
    assert den.degree() - num.degree() == 2
    infinity = -num.LC() / den.LC()
    identity(infinity - 1 / (2*h*(c-1)))
    rational = -(c**2 - c*h - c + 1) / (h*(c-1)*(c**2+1))
    identity(trace - infinity - rational)

    # Under u=w(1-w), R=P(w)P(1-w) has degree two.
    rr = ((1-c**2)**2*u**2 + (4*c**2 + 2*h**2*(1-c**2))*u
          + (c**2+h**2)*(h**2-1))
    identity(p * swap(p) - rr.subs(u, w*y))
    identity(rad * swap(rad) - ((w*y+h**2)**2-h**2))
    print("Verified rationalizations, removable endpoint, elliptic projection, pole "
          "cancellation, both residue sums, and quadratic-cover transformation.")


def check_candidate(filename):
    coeff = json.loads(Path(filename).read_text(encoding="utf-8"))
    assert len(coeff) == 6 and all(len(row) == 28 for row in coeff)
    totals = defaultdict(int)
    # After clearing the s-denominator, R_0=A(s)/z+B(s). Multiply
    # L(R_0) by z^6 and add each bivariate polynomial coefficient exactly.
    for r in range(6):
        for d in range(28):
            for j, a in enumerate(coeff[r][d]):
                for k, b in enumerate((-3, 3, -1)):
                    totals[d + 5 - r, j + k] += a * (-1)**r * factorial(r) * b
                if r == 0:
                    for k, b in enumerate((-2, 2)):
                        totals[d + 6, j + k] += a * b
    assert all(value == 0 for value in totals.values())
    print(f"Verified the candidate annihilates R_0 ({len(totals)} exact coefficient sums).")


if __name__ == "__main__":
    check_reduction()
    check_candidate(Path(__file__).with_name("operator.json"))
