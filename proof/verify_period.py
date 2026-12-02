"""Compare contour quadrature with direct enumeration of labelled paired walks."""

from collections import defaultdict
from fractions import Fraction
import mpmath as mp


def finite_series(s, z, length, vertex=1):
    table = {(0, 0): 1}
    total = Fraction(1)
    for n in range(1, length + 1):
        updated = defaultdict(int)
        for (a, b), weight in table.items():
            for dx in (-1, 1):
                for dy in (-1, 1):
                    if a + dx >= 0 and b + dy >= 0:
                        mark = (vertex if a == b else 1) * (s if a == b and dx == dy else 1)
                        updated[a + dx, b + dy] += mark * weight
        table = updated
        total += z**n * sum(weight for (a, b), weight in table.items() if a == b)
    return total


def contour(s, z, nodes, vertex=1):
    a = 1 - 1 / (s * vertex)
    correction = a - 2 * z * (1 - 1 / s)

    def resolvent(w):
        delta = w * mp.sqrt(1 - 4 * z**2 / w**2)
        r = 2 * z / (w + delta)
        f = 1 / (w - a - 2 * z * r / s)
        return (f, f * r,
                (1 + correction * f) / (w - 2 * z),
                (1 + correction * f * r) / (w - 2 * z))

    value = mp.mpc(0)
    for j in range(nodes):
        w = mp.exp(2j * mp.pi * j / nodes) / 2
        _, f1, _, u1 = resolvent(w)
        f0, _, u0, _ = resolvent(1 - w)
        value += w * (u1 * f0 - f1 * u0) / (s * vertex)
    return value / nodes


def to_mp(q):
    return mp.mpf(q.numerator) / q.denominator


if __name__ == "__main__":
    mp.mp.dps = 60
    for s, z, vertex in ((Fraction(11, 10), Fraction(1, 25), Fraction(1)),
                         (Fraction(9, 10), Fraction(-1, 20), Fraction(1)),
                         (Fraction(21, 20), Fraction(1, 30), Fraction(1)),
                         (Fraction(11, 10), Fraction(1, 25), Fraction(10, 9)),
                         (Fraction(1), Fraction(-1, 20), Fraction(9, 10))):
        n = 30
        exact = finite_series(s, z, n, vertex)
        value = contour(to_mp(s), to_mp(z), 240, to_mp(vertex))
        ratio = 4 * max(1, abs(s)) * max(1, abs(vertex)) * abs(z)
        bound = ratio ** (n + 1) / (1 - ratio)
        difference = abs(value - to_mp(exact))
        assert difference < to_mp(bound) + mp.mpf("1e-45")
        print(f"s={s}, v={vertex}, z={z}, difference={mp.nstr(difference, 5)},"
              f" omitted-series bound={mp.nstr(to_mp(bound), 5)}")
