"""Independent exact control on a 3 by 2 by 2 free piece of the cubic lattice."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

# Edge factors d+sigma_i*sigma_j have tanh(K)=1/d. Common factors cancel.
sites = list(product(range(3), range(2), range(2)))
edges = [(i, j, a) for i, x in enumerate(sites) for j, y in enumerate(sites)
         if i < j and sum(abs(s-t) for s, t in zip(x, y)) == 1
         for a in range(3) if x[a] != y[a]]
assert len(edges) == 20
mirror = [sites.index((2-x, y, z)) for x, y, z in sites]
top = range(8, 12)
bottom = range(4)


def check(den):
    # Raw moments of the eight outer spins by summing over the four middle spins.
    mass = [0] * 256
    for bits in range(4096):
        spins = [1 - 2*((bits >> j) & 1) for j in range(12)]
        mass[(bits & 15) | ((bits >> 4) & 240)] += prod(
            den[a]+spins[i]*spins[j] for i, j, a in edges)
    for i in range(8):
        for j in range(256):
            if (j >> i) & 1:
                continue
            k = j | (1 << i)
            mass[j], mass[k] = mass[j]+mass[k], mass[j]-mass[k]

    def moment(*indices):
        mask = 0
        for i in indices:
            mask ^= 1 << (i if i < 4 else i-4)
        return mass[mask]

    count = 0
    worst = Fraction(0)
    for bcd in combinations(bottom, 3):
        q = (*bcd, *(mirror[i] for i in bcd))
        six = moment(*q)
        m = max(moment(i,j) for i,j in combinations(q, 2))
        assert 0 < six * moment()**2 <= 15*m**3 <= 51*m**3
        for w in product(range(-2,3), repeat=4):
            if not any(w):
                continue
            single = sum(u*v*moment(i,mirror[j])
                         for i,u in zip(top,w) for j,v in zip(top,w))
            mixed = sum(u*moment(i,*bcd) for i,u in zip(top,w))
            assert 0 < single
            assert mixed**2 <= single*six
            for b in bcd:
                linear = sum(u*moment(i,b) for i,u in zip(top,w))
                assert linear**2 <= single*moment(b,mirror[b])
            worst = max(worst, Fraction(mixed**2, single*six))
            count += 1
    print(f"d={den}  Z={mass[0]}  quadruples={count}  max squared ratio={worst}")
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks")
    cases = sum(check(den) for den in [(2,2,2), (3,3,3), (3,4,5), (11,7,3)])
    print(f"{cases} triple and {3*cases} repeated-mark comparisons passed")
