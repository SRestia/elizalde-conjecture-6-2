"""Exact annihilation of the three elementary residue contributions."""

import json
from math import factorial
from pathlib import Path
from flint import fmpq, fmpq_mpoly_ctx


def main():
    data = json.loads(Path(__file__).with_name("operator.json").read_text())
    assert len(data) == 6 and all(len(row) == 28 for row in data)
    ring = fmpq_mpoly_ctx.get(("c", "x"))
    c, x = ring.gens()
    s = c + 1
    zero = ring.constant(0)

    def weight(row):
        value = zero
        for coefficient in reversed(row):
            value = s * value + coefficient
        return value

    operator = [[weight(row) for row in block] for block in data]
    # R0=(2cz+Y)/(2z(c-1)(1+c^2)). Here x represents z.
    y = -c*c + c - 1
    test = zero
    for i, block in enumerate(operator):
        polynomial = sum((row * x**d for d, row in enumerate(block)), zero)
        numerator = (2*c*x + y) * x**5 if i == 0 else (-1)**i * factorial(i) * y * x**(5-i)
        test += polynomial * numerator
    assert not test, "The rational trace term is not annihilated"

    # Here x parametrizes a root of w^2-c^2(1-w)^2=4z^2.
    w = c*(x*x+1)
    v = 2*x
    d = w+v
    t = c*(1-x*x)
    k = x*x + 1 + 2*c*x
    # The even part of the four sheet residues, before tracing over the two
    # roots. All expressions below use homogeneous coordinates (w,v,t)/d.
    u = 1+c*c
    kp = w+c*c*v
    numerator = c*v*((t-s*w+c*d)*d*u*(w-t)
                     + c*(d-t)*(d-2*w)*(u*d-s*c*w))
    denominator = 4*kp*u*t*(w-t)*(v-t)
    trace_numerator = 2*(y*d+c*t)+u*d
    trace_denominator = 4*(c-1)*t*u
    centered_numerator = s*d*kp
    centered_denominator = 4*(1-c*c)*(c*c*d*d+(1-c*c)*t*t)
    assert (numerator*trace_denominator*centered_denominator
            == denominator*(trace_numerator*centered_denominator
                            + centered_numerator*trace_denominator))

    g = 4*x*x - t*t
    h = (1-x*x)*(2*x-t)*k
    n = (1+c*x)*(2*x-c*(x*x+1))
    j = k*h*g
    m = c*k*j
    test = zero
    for i, block in enumerate(operator):
        # All six order coefficients share this homogenization denominator.
        homogeneous = sum((row * t**degree * (2*d)**(27-degree)
                           for degree, row in enumerate(block)), zero)
        test += homogeneous * n * m**(5-i)
        if i < 5:
            log_term = (-(i+1)*k*g*h.derivative("x")
                        + (fmpq(1,2)-i)*k*h*g.derivative("x")
                        - 2*i*h*g*k.derivative("x"))
            n = -d*d*(j*n.derivative("x") + log_term*n)
    assert not test, "The moving-pole algebraic residue is not annihilated"
    print("The rational trace and both radical residues are annihilated over Q(s,z).")


if __name__ == "__main__":
    main()
