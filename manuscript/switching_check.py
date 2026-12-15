"""Exact controls for localized switching and the strip determinant. Python 3.11+."""

from itertools import combinations, product
from fractions import Fraction as Q


def graph_check():
    # Edge weight 2 for equal spins and 1 otherwise, so tanh K=1/3 < K.
    # Check the displayed inequality even with K replaced by 1/3.
    pairs = list(combinations(range(5), 2))
    bond = [(1 << i) | (1 << j) for i, j in pairs]
    graphs = checks = 0
    for mask in range(1 << len(bond)):
        edges = [e for i, e in enumerate(bond) if (mask >> i) & 1]
        reach = 1
        for e in range(4):
            for f in edges:
                if f & reach:
                    reach |= f
        if reach != 31:
            continue
        graphs += 1
        # Unnormalized moments via the exact Walsh transform of all spin weights.
        w = [1 << sum((s & e).bit_count() != 1 for e in edges) for s in range(32)]
        for bit in (1, 2, 4, 8, 16):
            for a in range(32):
                if a & bit == 0:
                    w[a], w[a | bit] = w[a] + w[a | bit], w[a] - w[a | bit]
        z = w[0]
        oriented = [
            (a, b)
            for a, b in product(range(5), repeat=2)
            if a != b and (1 << a) | (1 << b) in edges
        ]
        assert len(oriented) == 2 * len(edges)

        def g(i, j):
            return w[(1 << i) ^ (1 << j)]

        for x, y in product(range(5), repeat=2):
            if x == y:
                continue

            def cov(k, neighbor):
                return z * w[(1 << x) ^ (1 << y) ^ (1 << k) ^ (1 << neighbor)] - g(
                    x, y
                ) * g(k, neighbor)

            totals = [
                sum(
                    cov(k, neighbor)
                    for neighbor in range(5)
                    if (k, neighbor) in oriented
                )
                for k in range(5)
            ]
            for u, v in oriented:
                left = g(x, u) * g(v, y)
                assert abs(left - g(x, v) * g(u, y)) <= cov(u, v)
                # All terms multiplied by 3 Z**4.
                a = 3 * z * z * left
                b = 3 * z * z * cov(u, v) + 3 * z * g(x, y) * g(u, y) * g(v, y)
                c = sum(g(u, k) * g(v, k) * totals[k] for k in range(5))
                assert a <= b + c
                checks += 1
    assert (graphs, checks) == (728, 165600)
    print("Connected labeled graphs on five vertices", graphs)
    print("Ordered tests passing both switching and determinant", checks)


def strip_check():
    # Exact g and energy covariances on a two-leg ladder, periodic along the legs.
    n = 10
    # Row states (s,t) are the two legs. The reference bond lies along the first leg.
    # Sum over all states after fixing one spin by symmetry.
    edges = [(k * n + i, k * n + (i + 1) % n) for k in range(2) for i in range(n)]
    edges += [(i, n + i) for i in range(n)]
    masks = [(1 << i) | (1 << j) for i, j in edges]
    g = [0] * n
    pair = [0] * n
    z = base = 0
    for cfg in range(1 << (2 * n - 1)):
        wt = 1 << sum((cfg & e).bit_count() != 1 for e in masks)
        ref = 1 - 2 * ((cfg & masks[0]).bit_count() == 1)
        z += wt
        base += wt * ref
        for t in range(n):
            g[t] += wt * (1 - 2 * ((cfg & ((1 << (n + t)) | 1)).bit_count() == 1))
            pair[t] += wt * ref * (1 - 2 * ((cfg & masks[n + t]).bit_count() == 1))
    u = [Q(a, z) for a in g]
    c = [Q(a, z) - Q(base, z) ** 2 for a in pair]
    for r in (1, 2):
        m = 2 * r - 1
        band = range(-m, m + 1)
        lhs = sum(c[t] for t in band)
        det = sum(u[t] ** 2 - u[t - 1] * u[t + 1] for t in band)
        rhs = (
            sum((u[t - 1] - u[t + 1]) ** 2 for t in band) / 2
            + u[m] ** 2
            - u[m + 1] ** 2
        )
        floor = (u[0] - u[2 * r]) ** 2 / r
        assert lhs >= det == rhs >= floor > 0
        print("Periodic two-leg ladder, r =", r, "sum", lhs, "lower", floor)


if __name__ == "__main__":
    graph_check()
    strip_check()
