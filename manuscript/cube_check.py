"""Exact radius-one free exit polynomial. Requires Python 3.11 or later."""

from fractions import Fraction
from math import log

N = 9
STATES = range(1 << N)
EDGES = [(i, i + 1) for i in range(N) if i % 3 != 2] + [(i, i + 3) for i in range(6)]


def spin(s, i):
    return 2 * ((s >> i) & 1) - 1


def layers():
    assert len(EDGES) == 12
    intra = [sum(spin(s, i) == spin(s, j) for i, j in EDGES) for s in STATES]
    total = [sum(spin(s, i) for i in range(N)) for s in STATES]
    sides = [
        sum(spin(s, i) * ((i % 3 != 1) + (i // 3 != 1)) for i in range(N))
        for s in STATES
    ]
    z = [0] * 55
    h = [0] * 55
    face = [0] * 55
    for mid in STATES:
        center = spin(mid, 4)
        counts, marks, ends = [0] * 22, [0] * 22, [0] * 22
        for side in STATES:
            a = intra[side] + N - (side ^ mid).bit_count()
            counts[a] += 1
            marks[a] += total[side] + sides[side]
            ends[a] += total[side]
        for a, ca in enumerate(counts):
            if not ca:
                continue
            for b, cb in enumerate(counts):
                if not cb:
                    continue
                j = intra[mid] + a + b
                z[j] += ca * cb
                h[j] += center * (ca * cb * sides[mid] + marks[a] * cb + ca * marks[b])
                face[j] += center * ends[a] * cb
    assert sum(z) == 2**27 and sum(h) == 0
    assert z[0] == z[54] == 2 and h[54] == 108
    assert all(v == 6 * w for v, w in zip(h, face, strict=True))
    assert z == z[::-1]  # Bipartite spin flip.
    return z, h


def evaluate(coeffs, x):
    acc = Fraction(0)
    for v in reversed(coeffs):
        acc = acc * x + v
    return acc


def main():
    z, h = layers()
    poly = [0] * 56
    for i, (v, w) in enumerate(zip(z, h, strict=True)):
        poly[i] -= 2 * w + v
        poly[i + 1] += 2 * w - v
    lo, hi = Fraction(1), Fraction(2)
    assert evaluate(poly, lo) < 0 < evaluate(poly, hi)
    for _ in range(45):
        x = (lo + hi) / 2
        if evaluate(poly, x) < 0:
            lo = x
        else:
            hi = x
    assert evaluate(poly, lo) < 0 < evaluate(poly, hi)
    for x in (lo, hi, Fraction(3, 2)):
        score = (x - 1) * evaluate(h, x) / ((x + 1) * evaluate(z, x))
        assert evaluate(poly, x) == (2 * score - 1) * (x + 1) * evaluate(z, x)
    print("Physical bonds 54, exits 54, full spin assignments", sum(z))
    print("All 55 coefficients agree for all exits versus six times one face")
    print("Degree", len(poly) - 1, "coefficients in ascending order", poly)
    print("Exact interval for the unique X > 1 root", lo, hi)
    print("K approximation only", log(float((lo + hi) / 2)) / 2)


if __name__ == "__main__":
    main()
