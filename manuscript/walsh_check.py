"""Finite exact checks for the four-colour proof. Python 3.11+ standard library."""

from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction


def require(test):
    if not test:
        raise ArithmeticError("four-colour verification failed")


def sign(bit):
    return -1 if bit & 1 else 1


def dot(x, y):
    return (x & y).bit_count() & 1


def q(x):
    return int(x == 3)


def swap(x):
    return (x >> 1) | ((x & 1) << 1)


F = range(4)
O2 = [[sign(q(i) ^ dot(i, p)) for p in F] for i in F]


def walsh():
    for i, j in product(F, repeat=2):
        require(sum(O2[i][p] * O2[j][p] for p in F) == 4 * (i == j))
    # Insertions scaled by 16, grouped by the common colour assignment.
    all_equal = sum(O2[0][p] * O2[1][p] * O2[2][p] * O2[3][p] for p in F)
    require(all_equal == -4)
    for j in (1, 2, 3):
        k, last = (v for v in F if v != 0 and v != j)
        pairs = sum(
            O2[0][p] * O2[j][p] * O2[k][r] * O2[last][r]
            for p, r in product(F, repeat=2)
            if p != r
        )
        require(pairs == 4)
    print("O orthogonal, all-equal coefficient -1/4, each split-pair coefficient +1/4")

    # All quadratic normal forms independently generate all 2^8 sign assignments.
    signs = set()
    support_classes = defaultdict(Counter)
    count = 0
    for a, b, c, d in product(range(2), repeat=4):
        for u, v in product(F, repeat=2):
            s = tuple(sign((a & q(p)) ^ dot(u, p) ^ c) for p in F)
            t = tuple(sign((b & q(p)) ^ dot(v, p) ^ d) for p in F)
            signs.add((s, t))
            lam = u ^ v
            A = v ^ (b * lam)
            D = c ^ d ^ q(lam)
            values = []
            for h, i in product(F, repeat=2):
                direct = sum(O2[i][p] * s[p] * t[p ^ h] for p in F)
                if a == b:
                    value = 2 * (i == (lam ^ (b * swap(h)))) * sign(dot(A, h) ^ D)
                else:
                    value = sign(dot(swap(lam), i) ^ dot(A, h) ^ D ^ (b & dot(i, h)))
                require(direct == 2 * value)
                values.append(value)
                count += 1
            support = tuple(j for j, value in enumerate(values) if value)
            require(len(support) == (4 if a == b else 16))
            require(all(abs(values[j]) == (2 if a == b else 1) for j in support))
            negative = sum(1 << j for j, k in enumerate(support) if values[k] < 0)
            support_classes[support][negative] += 1
    require(len(signs) == 256)
    print("Sign assignments", len(signs), "verified Walsh entries", count)
    # The unnormalized Walsh transform of each sign-count vector gives all
    # monomial signs on that support, including the empty mask.
    totals = defaultdict(Counter)
    for support, hist in support_classes.items():
        w = [hist[i] for i in range(1 << len(support))]
        for k in range(len(support)):
            for i in range(len(w)):
                if not i >> k & 1:
                    j = i | (1 << k)
                    w[i], w[j] = w[i] + w[j], w[i] - w[j]
        require(min(w) >= 0)
        totals[len(support)].update(w)
    require(len(support_classes) == 9)
    for length, hist in sorted(totals.items()):
        print(
            "Support size",
            length,
            "signed parity sums and multiplicities",
            sorted(hist.items()),
        )
    print(
        "Nonnegative support/parity sums", sum(sum(c.values()) for c in totals.values())
    )


def reach(edges, colours, active, root):
    cluster = 1 << root
    while True:
        old = cluster
        for edge, c in zip(edges, colours, strict=True):
            if (active >> c) & 1 and edge & cluster:
                cluster |= edge
        if cluster == old:
            return cluster


def enumerate_graph(name, n, graph):
    edges = [(1 << x) | (1 << y) for x, y in graph]
    L = 0
    R = [0, 0, 0]
    T = [0, 0, 0]
    visits = [0, 0, 0]
    second = [0, 0, 0]
    S = [0] * (n - 4)
    for colours in product(F, repeat=len(edges)):
        parity = [0] * 4
        for c, edge in zip(colours, edges, strict=True):
            parity[c] ^= edge
        if parity == [15, 0, 0, 0]:
            L += 1
        for z in range(4, n):
            if parity[0] == 1 | (1 << z) and all(
                parity[i] == (1 << i) | (1 << z) for i in F
            ):
                S[z - 4] += 1
        if parity[2] or parity[3] or parity[0] not in (3, 5, 9):
            continue
        j = (3, 5, 9).index(parity[0])
        require(parity[1] == 15 ^ parity[0])
        R[j] += 1
        T[j] += int((reach(edges, colours, 3, 0) & 15) == 15)
        other_root = 2 if j == 0 else 1
        nz = (
            reach(edges, colours, 5, 0) & reach(edges, colours, 10, other_root) & ~15
        ).bit_count()
        visits[j] += nz
        second[j] += nz * nz
    require(T[0] == T[1] == T[2] and all(x == sum(S) for x in visits))
    require(sum(R) - L == 2 * T[0] and L**2 <= sum(x * x for x in R))
    for i, j in ((0, 1), (1, 2), (2, 0)):
        require(R[i] * R[j] <= T[0] * (R[i] + R[j]))
        require(sum(S) ** 2 <= T[0] * (second[i] + second[j]))
    print(
        name,
        "assignments",
        4 ** len(graph),
        "L",
        L,
        "R",
        R,
        "T",
        T[0],
        "S_z",
        S,
        "Q",
        second,
        "gap",
        sum(x * x for x in R) - L**2,
    )


def spin_sum():
    # A finite 2x2x2 cube. e^(2K)=3/2 so every spin weight is an integer.
    edges = [(i, i ^ (1 << k)) for i in range(8) for k in range(3) if not i >> k & 1]
    require(len(edges) == 12)
    z = 0
    points = [[0] * 8 for _ in range(8)]
    four = 0
    for spins in product((-1, 1), repeat=8):
        aligned = sum(spins[i] == spins[j] for i, j in edges)
        weight = 3**aligned * 2 ** (12 - aligned)
        z += weight
        for i, j in product(range(8), repeat=2):
            points[i][j] += weight * spins[i] * spins[j]
        four += weight * spins[0] * spins[1] * spins[2] * spins[3]
    G = [[Fraction(x, z) for x in row] for row in points]
    J = (
        G[0][1] * G[2][3] + G[0][2] * G[1][3] + G[0][3] * G[1][2] - Fraction(four, z)
    ) / 2
    U = range(4, 8)
    vals = [G[i][j] for i in F for j in U]
    h, m = max(vals), min(vals)
    lhs = len(U) ** 2 * m**8
    rhs = 8 * J * h**4 * sum(G[i][j] ** 2 for i, j in product(U, repeat=2))
    require(0 < lhs <= rhs)
    print("Cube J", J, "finite inequality left/right", lhs / rhs)


if __name__ == "__main__":
    walsh()
    enumerate_graph("disjoint", 4, [(0, 1), (2, 3)])
    enumerate_graph("star", 5, [(i, 4) for i in F])
    enumerate_graph("K4", 4, [(i, j) for i in F for j in F if i < j])
    enumerate_graph("bridge", 6, [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (4, 5)])
    enumerate_graph("wheel", 5, [(i, 4) for i in F] + [(i, (i + 1) % 4) for i in F])
    enumerate_graph(
        "ladder",
        6,
        [
            (0, 4),
            (1, 4),
            (2, 5),
            (3, 5),
            (4, 5),
            (4, 5),
            (0, 1),
            (1, 2),
            (2, 3),
            (3, 0),
        ],
    )
    spin_sum()
