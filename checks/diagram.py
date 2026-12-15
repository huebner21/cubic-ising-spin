"""Exact finite-graph checks for manuscript/Current.md, equations (3), (6), (7).

Run from the repository root with Python 3 (standard library only):
    python3 checks/diagram.py | diff -u checks/diagram.log -

We check (3) and the result of substituting (7) for both groups in (6),
for every choice of two distinct pairings. We do not enumerate currents.
These finite tests are independent checks of the spin-moment consequences,
not proofs of the random-current identities or of infinite-volume theorems.

Source of all input data: the graph generator below. At n=6 exhaust every
labelled simple graph. At n=7,8,9 sample masks with replacement from a single
random.Random stream seeded by 491, with denominator draws interleaved after
each mask. The reference run used CPython 3.14.2. The digest hashes the
concatenation, for each graph in order, of one byte for n and one byte per
potential edge (lexicographic order, 0 absent, k for tanh K_e = 1/k).
"""

from hashlib import sha256
from itertools import combinations
from random import Random

SEED = 491
SAMPLES = 500
MARKS = (1, 2, 4, 8)  # singleton bit masks for vertices 0 through 3


def graph_parameters(n, rng):
    """Emit the denominators of each graph in the deterministic test suite."""
    size = n * (n - 1) // 2
    masks = (
        range(1 << size)
        if n == 6
        else (rng.getrandbits(size) for _ in range(SAMPLES))
    )
    for mask in masks:
        yield [
            (3 if n == 6 else rng.randrange(2, 14)) if mask & (1 << t) else 0
            for t in range(size)
        ]


def moment_numerators(n, denominators):
    """Return integers g[S] with <prod_{i in S} sigma_i> = g[S]/g[0].

    Expand the spin weight as a product of k + sigma_i sigma_j on present
    edges, dropping common factors. Multiplication by sigma_i sigma_j toggles
    those two indices. Averaging over independent uniform spins extracts the
    constant coefficient. This also handles graphs with isolated vertices.
    """
    g = [1] + [0] * ((1 << n) - 1)
    for (i, j), k in zip(combinations(range(n), 2), denominators):
        if k:
            edge = (1 << i) | (1 << j)
            g = [k * x + g[s ^ edge] for s, x in enumerate(g)]
    return g


def check(g, sites):
    """Clear denominators by multiplying all final inequalities by g[0]^8."""
    a, b, c, d = MARKS
    twice_j = (
        g[a ^ b] * g[c ^ d]
        + g[a ^ c] * g[b ^ d]
        + g[a ^ d] * g[b ^ c]
        - g[0] * g[a ^ b ^ c ^ d]
    )
    if twice_j < 0:
        raise ArithmeticError("negative fourth-cumulant deficit")

    rows = [g[i ^ z] for i in MARKS for z in sites]
    m, h = min(rows), max(rows)
    bubble = sum(g[z ^ w] ** 2 for z in sites for w in sites)
    if len(sites) ** 2 * m**8 > 4 * twice_j * h**4 * bubble:
        raise ArithmeticError("equation (3) failed")

    star = sum(g[a ^ z] * g[b ^ z] * g[c ^ z] * g[d ^ z] for z in sites)

    def visit(i, j, z, w):
        # The right-hand side of (7) multiplied by g[0]^3.
        return g[z ^ w] * (g[i ^ z] * g[j ^ w] + g[i ^ w] * g[j ^ z])

    def diagram(i, j, k, l):
        return sum(
            visit(i, j, z, w) * visit(k, l, z, w)
            for z in sites
            for w in sites
        )

    diagrams = (diagram(a, b, c, d), diagram(a, c, b, d), diagram(a, d, b, c))
    for p, q in combinations(diagrams, 2):
        if 2 * star**2 > twice_j * (p + q):
            raise ArithmeticError("combined consequence of (6) and (7) failed")
    return star > 0


def main():
    print("Marks = vertices 0,1,2,3. Zero field. Each undirected edge counted once.")
    print("n=6: exhaustive, tanh K_e = 1/3, all nonempty subsets of {4,5}.")
    print(f"n=7..9: {SAMPLES} masks per n, seed {SEED}, tanh K_e = 1/k, k=2..13.")
    print("For n=7..9 use all unmarked vertices and the even unmarked vertices.")
    rng = Random(SEED)
    digest = sha256()
    graphs = cases = positive = 0
    for n in range(6, 10):
        vertices = [1 << i for i in range(4, n)]
        subsets = (
            [vertices, vertices[:1], vertices[1:]]
            if n == 6
            else [vertices, vertices[::2]]
        )
        count = nonzero = 0
        for denominators in graph_parameters(n, rng):
            count += 1
            digest.update(bytes([n, *denominators]))
            g = moment_numerators(n, denominators)
            for sites in subsets:
                try:
                    nonzero += int(check(g, sites))
                except ArithmeticError as error:
                    raise ArithmeticError(
                        f"{error}, n={n}, denominators={denominators}, site masks={sites}"
                    ) from error
        graphs += count
        cases += count * len(subsets)
        positive += nonzero
        print(f"n={n}: graphs={count}, cases={count * len(subsets)}, positive star={nonzero}")
    print(f"Graph data SHA-256 = {digest.hexdigest()}")
    print(f"PASS: graphs={graphs}, cases={cases}, positive star={positive}")
    print(f"Equation (3) checks={cases}, two-pairing checks={3 * cases}")


if __name__ == "__main__":
    main()
