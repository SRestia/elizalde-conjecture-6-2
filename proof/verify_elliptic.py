"""Exact Hermite reduction for the elliptic summand of Elizalde's Dyck series."""

from pathlib import Path
import json

from flint import fmpq, fmpq_mpoly_ctx


def main():
    data = json.loads(Path(__file__).with_name("operator.json").read_text())
    ring = fmpq_mpoly_ctx.get(("u", "s", "z"))
    small = fmpq_mpoly_ctx.get(("s", "z"))
    u, s, z = ring.gens()
    t = (s-1)**2
    a, b, c = 1-t, 2*t, -t-4*z*z
    R = a*a*u*u + (a*b-2*a*c+b*b)*u + c*(a+b+c)
    V = (1-4*u)*((u+4*z*z)**2-4*z*z)
    numerator = (1-2*z)*(1-4*u)*(u+2*z+4*z*z)
    H = ring.constant(0)
    for i, terms in enumerate(data):
        op = ring.from_dict({(0,j,d):k for d,row in enumerate(terms)
                             for j,k in enumerate(row) if k})
        H += op*numerator*(z*R*V)**(5-i)
        numerator = (z*R*V*numerator.derivative("z") - numerator*
                     ((i+1)*R*V+(i+1)*z*R.derivative("z")*V
                      +fmpq(2*i+1,2)*z*R*V.derivative("z")))

    def by_u(poly):
        rows = [{} for _ in range(poly.degrees()[0]+1)]
        for (degree, ds, dz), value in poly.terms():
            rows[degree][(ds,dz)] = value
        return [small.from_dict(row) for row in rows]

    h = by_u(H)
    lead = by_u(R*V)
    drift = by_u(-5*R.derivative("u")*V-fmpq(9,2)*R*V.derivative("u"))
    # Check h = (RV) B' + drift*B in Q(s,z)[u]. The leading pivot for
    # B = u^k is lead[5]*(k-47/2), never zero for integral k.
    assert len(lead)==6 and len(drift)==5 and drift[4]==-fmpq(47,2)*lead[5]
    # Preclear denominators depending only on the parameters. All following
    # divisions by the pivot must be exact even in Q[s,z].
    highest = len(h)-5
    scale = lead[5]**(highest+1)
    h = [v*scale for v in h]
    for k in range(highest,-1,-1):
        pivot = lead[5]*(k-fmpq(47,2))
        coeff, rem = divmod(h[k+4],pivot)
        assert not rem
        for i in range(5):
            h[k+i] -= coeff*(k*lead[i+1]+drift[i])
        if k:
            h[k-1] -= coeff*k*lead[0]
        assert not h[k+4]
    assert not any(h), "The proposed differential has a nonzero remainder"
    print("Elliptic differential is exact over Q(s,z). Primitive numerator degree:",highest)


if __name__ == "__main__":
    main()
