"""Exact finite controls for actual-kernel factorization, not gauge quadrature.

The analytic transfer uses literal October factorization and Reach lemmas.
This independent enumeration retains normalized tag masses, zero masses,
shared site tags, and every bond-tag/noise factor. It checks only the finite
algebra and the necessity of including bonds incident to resummed site tags.
"""

from fractions import Fraction as F
from itertools import product
from random import Random


EDGES = ((0, 1), (1, 2), (2, 3), (3, 0))
CHANGED_SITES = {0}
CHANGED_BONDS = {0, 3}


def direct_kernel(site, bond_mass, noise):
    result = F(0)
    for s in product(range(2), repeat=4):
        a = F(1)
        for x in range(4):
            a *= site[x][s[x]]
        for r in product(range(2), repeat=4):
            v = a
            for b, (x, y) in enumerate(EDGES):
                v *= bond_mass[b][s[x], s[y]][r[b]]
                v *= noise[b][s[x], s[y]][r[b]]
            result += v
    return result


def summed_kernel(site, bond_mass, noise):
    result = F(0)
    for s in product(range(2), repeat=4):
        v = F(1)
        for x in range(4):
            v *= site[x][s[x]]
        for b, (x, y) in enumerate(EDGES):
            v *= sum(bond_mass[b][s[x], s[y]][r]
                     * noise[b][s[x], s[y]][r] for r in range(2))
        result += v
    return result


def random_pair(rng):
    q = F(rng.randrange(5), 4)
    return q, 1-q


def make_data(rng):
    site = [random_pair(rng) for _ in range(4)]
    bond_mass = [{(a, b): random_pair(rng)
                  for a, b in product(range(2), repeat=2)} for _ in EDGES]
    noise = [{(a, b): tuple(F(rng.randrange(1, 5), 4) for _ in range(2))
              for a, b in product(range(2), repeat=2)} for _ in EDGES]
    return site, bond_mass, noise


def main():
    rng = Random(142249)
    cases = 72
    zero_cases = 0
    for _ in range(cases):
        old = make_data(rng)
        candidate = make_data(rng)
        new = (
            [candidate[0][x] if x in CHANGED_SITES else old[0][x]
             for x in range(4)],
            [candidate[1][b] if b in CHANGED_BONDS else old[1][b]
             for b in range(4)],
            [candidate[2][b] if b in CHANGED_BONDS else old[2][b]
             for b in range(4)],
        )
        if any(0 in p for data in (old, new) for p in data[0]):
            zero_cases += 1
        ko, kn = direct_kernel(*old), direct_kernel(*new)
        assert ko == summed_kernel(*old)
        assert kn == summed_kernel(*new)
        assert F(1, 16) <= kn/ko <= 16
        # Exact actual-event denominator: odd sign sectors with ratio kn/ko.
        probability = kn/(ko+kn)
        assert F(1, 17) <= probability <= F(16, 17)

    assert zero_cases > 0

    # Sharp boundary and counterexample to omitting the incident bond set.
    site_old = [(F(1), F(0))]+[(F(1, 2), F(1, 2))]*3
    site_new = [(F(0), F(1))]+site_old[1:]
    masses = [{(a,b): (F(1, 2),F(1, 2))
               for a,b in product(range(2),repeat=2)} for _ in EDGES]
    noise = []
    for edge in EDGES:
        data = {}
        for a,b in product(range(2),repeat=2):
            if 0 in edge:
                s0 = a if edge[0] == 0 else b
                val = F(1) if s0 else F(1, 4)
            else:
                val = F(1, 2)
            data[a,b] = val,val
        noise.append(data)
    lo = direct_kernel(site_old,masses,noise)
    hi = direct_kernel(site_new,masses,noise)
    assert hi/lo == 16
    assert hi/(hi+lo) == F(16, 17)
    assert lo/(hi+lo) == F(1, 17)
    assert hi/lo > 1  # wrong B=empty would assert <=1
    print(f"PASS: {cases} exact normalized-tag pairs; {zero_cases} with zero site masses")
    print("PASS: full site+bond enumeration equals bond-tag-first sum")
    print("PASS: local 2-bond ratio bound and exact sector denominator")
    print("PASS: sharp ratio 16; exact sector odds 1/17 and 16/17")
    print("NEGATIVE CONTROL: excluding incident bonds falsely predicts ratio <=1")
    print("SCOPE: finite algebra only; no physical gauge quadrature or Lean certification")


if __name__ == '__main__':
    main()
