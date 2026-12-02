"""Finite-field checks of the obsolete kernel and its period-equivalent replacement.

The characteristic-zero proof and the uniform construction are in whole-kernel.md.
Only the Python standard library is required.
"""

from hashlib import sha256
import json
from math import factorial
from pathlib import Path


P = 1009
ORDER = 5


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    out = [0] * max(len(a), len(b))
    for i, value in enumerate(a):
        out[i] = value
    for i, value in enumerate(b):
        out[i] = (out[i] + value) % P
    return trim(out)


def scale(a, scalar):
    return trim([scalar * value % P for value in a])


def mul(a, b):
    out = [0] * (len(a) + len(b))
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            out[i+j] = (out[i+j] + av*bv) % P
    return trim(out)


def power(a, n):
    out = [1]
    for _ in range(n):
        out = mul(out, a)
    return out


def ev(a, x):
    value = 0
    for coeff in reversed(a):
        value = (value*x + coeff) % P
    return value


def prime(a):
    return trim([i*a[i] % P for i in range(1, len(a))])


def rem(a, b):
    a = a[:]
    leading_inv = pow(b[-1], -1, P)
    while len(a) >= len(b):
        amount = -a[-1] * leading_inv
        a = add(a, [0] * (len(a)-len(b)) + scale(b, amount))
    return a


def interpolate(samples):
    result, product = [], [1]
    for x, y in samples:
        amount = (y-ev(result, x)) * pow(ev(product, x), -1, P)
        result = add(result, scale(product, amount))
        product = mul(product, [-x % P, 1])
    return result


def jet_mul(a, b):
    return mul(a, b)[:ORDER+1]


def jet_eval(poly, arg):
    result = []
    for coeff in reversed(poly):
        result = add(jet_mul(result, arg), [coeff])
    return result + [0] * (ORDER+1-len(result))


def jet_power(a, exponent, value):
    """Power of a unit with the chosen constant value, via a f' = exponent a' f."""
    out = [value]
    for n in range(1, ORDER+1):
        num = sum(((exponent+1)*k-n)*a[k]*out[n-k]
                  for k in range(1, min(n+1, len(a))))
        out.append(num * pow(n*a[0], -1, P) % P)
    return out


def kernel_coefficients(c):
    """N(w,z) times 2z(1+c^2)(1-2z), reduced mod p(w), in degree <= 1."""
    a = 1-c*c

    def at(z):
        p = [(-c*c-4*z*z) % P, 2*c*c % P, a % P]
        bar = scale(mul(mul([1, -2], [1, -1]),
                        mul([1+2*z, -1], [2*z*a+2*c*c, a])), -(1+c))
        reduced = rem(bar, p)
        return reduced + [0] * (2-len(reduced))

    # Division by p eliminates w^4,w^3,w^2; its constant term is quadratic in z.
    # Even the loose bound 8 on the numerator's degree is sufficient.
    grid = [at(z) for z in range(9)]
    polys = [interpolate([(z, row[i]) for z, row in enumerate(grid)]) for i in (0, 1)]
    assert all([ev(poly,z) for poly in polys] == at(z) for z in range(9, 20))
    return polys


def run(c, z, data):
    operator = [ev([ev(row,c+1) for row in block],z) for block in data]

    def apply(jet):
        return sum(op*factorial(i)*jet[i] for i,op in enumerate(operator)) % P

    zin = [z, 1]
    linear = 4*(1-c*c)
    delta = [(c*c+linear*z*z) % P, 2*linear*z % P, linear % P]
    roots = [r for r in range(1,P) if r*r % P == delta[0]]
    assert len(roots) == 2
    d1 = apply(jet_power(zin, -1, pow(z,-1,P)))
    d2 = apply(jet_power(delta, -pow(2,-1,P), pow(roots[0],-1,P)))
    at_infty = d1*pow(2*(c-1), -1, P) % P
    at_p = [(d1*pow(4*(c-1), -1, P) + sign*(c+1)*d2*pow(2*(1-c*c), -1, P)) % P
            for sign in (1,-1)]
    assert at_infty and all(at_p) and d2

    n0, n1 = [jet_eval(poly, zin) for poly in kernel_coefficients(c)]
    bottom = scale(jet_mul(zin, add([1],scale(zin,-2))), 2*(1+c*c))
    scalar_inv = jet_power(bottom, -1, pow(bottom[0],-1,P))
    rp = [1,0,1]
    wnum = add([0,1], scale(rp, -z))
    quartic = add(add(power(wnum,2), scale(power(rp,2),-c*c*z*z)), [0,0,-4*z*z])
    b = [1,0,P-1]
    denominator = mul(power(b,10), power(quartic,6))
    prim_den = mul(power(b,9), power(quartic,5))
    assert len(prim_den) == 39 and len(denominator) == 45

    def g(r):
        ri = pow(r, -1, P)
        v = z*(r+ri) % P
        w = (1-v) % P
        beta = z*(ri-r) % P
        p = (w*w-c*c*v*v-4*z*z) % P
        if not beta or not p:
            return None
        dz = [-8*z % P, -4 % P]
        inv_b = jet_power([beta*beta % P]+dz, -pow(2,-1,P), pow(beta,-1,P))
        inv_p = jet_power([p]+dz, -1, pow(p,-1,P))
        jet = jet_mul(jet_mul(add(n0,scale(n1,w)),scalar_inv), jet_mul(inv_b,inv_p))
        jet += [0] * (ORDER+1-len(jet))
        return ev(denominator,r)*apply(jet)*beta*ri % P

    samples = [(r,y) for r in range(1,90) if (y:=g(r)) is not None]
    # A differential regular at r=infinity has G of degree <= 42.
    G = interpolate(samples[:43])
    assert all(ev(G,r) == value for r,value in samples[43:])

    # Series division at infinity, followed by formal integration and taking
    # the polynomial part after multiplying by the primitive denominator.
    dj = denominator[::-1]
    gj = ([0]*(len(denominator)-len(G)) + G[::-1])
    inv = pow(dj[0],-1,P)
    coeff = []
    for i in range(40):
        rhs = gj[i] if i < len(gj) else 0
        coeff.append((rhs-sum(dj[k]*coeff[i-k] for k in range(1,min(i+1,len(dj)))))*inv % P)
    assert coeff[:2] == [0,0]
    integral = [0] + [-coeff[k+1]*pow(k,-1,P) % P for k in range(1,39)]
    U = trim((mul(prim_den[::-1],integral)+[0]*39)[:39][::-1])
    q = mul(b,quartic)
    log_num = add(scale(mul(prime(b),quartic),9), scale(mul(b,prime(quartic)),5))
    assert add(mul(q,prime(U)),scale(mul(log_num,U),-1)) == G
    digest = sha256(bytes(str(U),'ascii')).hexdigest()[:16]
    print(f'c={c}, z={z}, sqrt(Delta)={roots[0]}: infinity residues +/-{at_infty}, '
          f'p-root residues {at_p}, L(1/z)={d1}, L(1/sqrt(Delta))={d2}, '
          f'primitive degree {len(U)-1}, coefficient digest {digest}')


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('operator.json').read_text())
    for c in (2,3,5):
        for z in range(2,80):
            delta = (c*c+4*(1-c*c)*z*z) % P
            if delta and pow(delta,(P-1)//2,P) == 1:
                run(c,z,data)
                break
