"""Exact ballot-kernel sums and independent enumeration of small Dyck paths."""

from fractions import Fraction
from math import comb, pi, sqrt


def return_row(length, height_limit):
    center = comb(2 * length, length)
    current = center
    row = []
    for b in range(height_limit + 1):
        current = current * (length - b) // (length + b + 1)
        row.append(center - current)
    return row


def marked_totals(n):
    vertices = edges = 0
    ballot = [1]
    for i in range(n):
        after_vertex = return_row(n - i, i)
        after_edge = return_row(n - 1 - i, i + 1)
        for h in range(i % 2, i + 1, 2):
            pair = ballot[h] ** 2
            vertices += pair * after_vertex[h]
            down = after_edge[h - 1] if h else 0
            edges += pair * (after_edge[h + 1] + down)
        next_ballot = [0] * (i + 2)
        for h, count in enumerate(ballot):
            next_ballot[h + 1] += count
            if h:
                next_ballot[h - 1] += count
        ballot = next_ballot
    return edges, vertices


def enumerate_totals(n):
    totals = [0, 0]

    def extend(heights):
        h = heights[-1]
        remaining = 2 * n + 1 - len(heights)
        if not remaining:
            reflected = heights[::-1]
            common = [heights[j] == reflected[j] for j in range(n + 1)]
            totals[0] += sum(common[j] and common[j + 1] for j in range(n))
            totals[1] += sum(common[:-1])
            return
        if remaining > h:
            extend(heights + [h + 1])
        if h:
            extend(heights + [h - 1])

    extend([0])
    return tuple(totals)


if __name__ == "__main__":
    for n in range(10):
        assert marked_totals(n) == enumerate_totals(n)
    print("Exact marked sums agree with direct enumeration through semilength 9.")
    for n in (50, 150, 450, 900):
        edges, vertices = marked_totals(n)
        catalan = comb(2 * n, n) // (n + 1)
        edge_mean = float(Fraction(edges, catalan)) / sqrt(n)
        vertex_mean = float(Fraction(vertices, catalan)) / sqrt(n)
        print(f"n={n}, normalized means {edge_mean:.6f}, {vertex_mean:.6f}")
    print(f"Limits {2 / sqrt(pi):.6f}, {4 / sqrt(pi):.6f}")
