"""Check the binomial convolution against direct enumeration of folded Dyck paths."""

from collections import Counter
from math import comb


def enumerate_separations(n):
    counts = Counter()
    sums = Counter()
    heights = [0]

    def visit():
        height = heights[-1]
        remaining = 2 * n + 1 - len(heights)
        if not remaining:
            assert height == 0
            departures = sum(
                heights[i] == heights[-1-i] and heights[i+1] != heights[-2-i]
                for i in range(n)
            )
            counts[departures] += 1
            sums["height"] += heights[n]
            sums["common"] += sum(
                heights[i] == heights[-1-i] and heights[i+1] == heights[-2-i]
                for i in range(n)
            )
            return
        for next_height in (height-1, height+1):
            if 0 <= next_height < remaining:
                heights.append(next_height)
                visit()
                heights.pop()

    visit()
    return counts, sums


def half_line_rows(t, length):
    """Integer endpoint counts of the one-dimensional weighted reflected walk."""
    row = [1]
    totals, returns = [], []
    for _ in range(length + 1):
        totals.append(sum(row))
        returns.append(row[0])
        following = [0] * (len(row) + 1)
        following[1] = 2 * t * row[0]
        for h, weight in enumerate(row[1:], start=1):
            following[h-1] += weight
            following[h+1] += weight
        row = following
    return totals, returns


def check(n, distribution):
    for t in range(1, n+3):
        a, b = half_line_rows(t, n+1)
        paired = sum(
            comb(n-1, m) * (a[m+2]*b[n-1-m] - a[m]*b[n+1-m])
            for m in range(n)
        )
        assert paired == 2*t*sum(amount*t**e for e, amount in distribution.items())


if __name__ == "__main__":
    for n in range(1, 12):
        law, sums = enumerate_separations(n)
        catalan = comb(2*n, n) // (n+1)
        assert sum(law.values()) == catalan
        check(n, law)
        t = n//2
        central = comb(2*t, t)
        closed = central**2 if n % 2 == 0 else 2*central*comb(2*t+1, t)
        departures = sum(count*e for e, count in law.items())
        assert departures + 2*catalan == closed
        assert sums["height"] == departures + catalan
        assert 0 <= sums["common"] - departures <= 4*catalan
    print("Convolution, first moments, midpoint identity and energy bound pass through semilength 11.")
