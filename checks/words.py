"""Check the four-colour Taylor expansion on a square with exact integers.

Run python3 checks/words.py | diff -u checks/words.log - from the repository root.
For each mask and n = 0,...,4, check all 2^16 source tuples S, including odd
and empty sets. After clearing the common full partition factor Z(K)^4 and
multiplying the K^n coefficient by n!, the identity is

    sum_sigma sigma_S (sum_{i,e in D_i} sigma_iu sigma_iv)^n
      = 2^16 * number of allowed ordered words with boundary S.

The Walsh transform computes the left side for all S simultaneously. The
right side enumerates words with replacement, including repeated coloured
edges. These checks cover only the stated graph, masks and degrees.
"""

from functools import reduce
from itertools import product
from operator import xor

EDGES = ((0, 1), (1, 2), (2, 3), (3, 0))
MASKS = ((15, 15, 15, 15), (7, 11, 13, 14), (0, 1, 5, 15))
SIZE = 1 << 16  # bit 4*i + v identifies vertex v in colour i


def energies(masks):
    """Sum each allowed bond once, with a set bit denoting a negative spin."""
    spins = [[1 - 2 * ((bits >> v) & 1) for v in range(4)] for bits in range(16)]
    tables = []
    for mask in masks:
        edges = [edge for j, edge in enumerate(EDGES) if mask & (1 << j)]
        tables.append([sum(s[u] * s[v] for u, v in edges) for s in spins])
    # The last coordinate of product varies fastest. Put colour 0 there.
    return [sum(t) for t in product(*reversed(tables))]


def spin_sums(energy, n):
    values = [e**n for e in energy]
    for bit in range(16):
        step = 1 << bit
        for start in range(0, SIZE, 2 * step):
            for i in range(start, start + step):
                j = i + step
                values[i], values[j] = values[i] + values[j], values[i] - values[j]
    return values


def check(masks):
    letters = [
        ((1 << u) | (1 << v)) << (4 * i)
        for i, mask in enumerate(masks)
        for j, (u, v) in enumerate(EDGES)
        if mask & (1 << j)
    ]
    energy = energies(masks)
    print(f"masks={masks}, coloured edges={len(letters)}")
    for n in range(5):
        counts = [0] * SIZE
        repeated = 0
        for word in product(letters, repeat=n):
            counts[reduce(xor, word, 0)] += 1
            repeated += len(set(word)) < n
        for source, value in enumerate(spin_sums(energy, n)):
            if value != SIZE * counts[source]:
                raise ArithmeticError((masks, n, source, value, counts[source]))
        print(f"n={n} words={sum(counts)} repeated={repeated} empty={counts[0]}")


if __name__ == "__main__":
    for masks in MASKS:
        check(masks)
    print(f"PASS: {len(MASKS) * 5 * SIZE} coefficient comparisons")
