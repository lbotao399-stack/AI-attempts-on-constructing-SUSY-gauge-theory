"""Check connected scalar cycles and their moments on the full 2^4 AP free Wilson lattice.

Independent determinant polarization on all tagged subsets, with repeated marks and
the sixfold determinant power from the actual three-color, four-spin Majorana law.
"""
from fractions import Fraction
from functools import cache
from itertools import permutations
from pathlib import Path
from runpy import run_path

# -I omits the script directory from sys.path. Reuse the fixture by its exact file.
fixture = run_path(str(Path(__file__).with_name("verify_massless_pair.py")))


def masks(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            break
        sub = (sub-1) & mask


def run():
    sites, d = fixture["precision"]()
    propagator = fixture["fourier_inverse"](sites)
    assert d * propagator == fixture["sp"].eye(16)
    g = [[Fraction(value) for value in row] for row in propagator.tolist()]
    tags = (0, 0, 1, 3, 3, 7, 9, 10)
    n = len(tags)
    full = (1 << n) - 1

    @cache
    def shifted_det(chosen_sites):
        changed = d.copy()
        for i in range(len(sites)):
            if (chosen_sites >> i) & 1:
                changed[i, i] += 1
        return int(changed.det(method="domain-ge"))

    @cache
    def bare_derivative(mask):
        selected = [tags[i] for i in range(n) if (mask >> i) & 1]
        if len(set(selected)) != len(selected):
            return Fraction(0)  # One determinant is multi-affine in local masses.
        distinct = sum(1 << site for site in selected)
        return Fraction(sum((-1)**(len(selected) - u.bit_count())*shifted_det(u)
                            for u in masks(distinct)), shifted_det(0))

    # Multiply full tagged jets using the ordinary Leibniz rule, not a Gaussian
    # correlation or a source inverse. This evaluates derivatives of det(D)^6.
    @cache
    def moment(power, mask):
        if power == 1:
            return bare_derivative(mask)
        return sum(bare_derivative(s)*moment(power-1, mask ^ s) for s in masks(mask))

    @cache
    def connected(mask):
        first = mask & -mask
        return moment(6, mask) - sum(connected(s)*moment(6, mask ^ s)
                                      for s in masks(mask) if s != mask and s & first)

    cycle = {}
    orders = 0
    for mask in range(1, full+1):
        selected = [tags[i] for i in range(n) if mask & (1 << i)]
        total = Fraction(0)
        for perm in permutations(selected[1:]):  # Repeated values still tag distinct insertions.
            path = (selected[0],) + perm
            value = Fraction(1)
            for i, src in enumerate(path):
                value *= g[src][path[(i+1) % len(path)]]
            total += value
            orders += 1
        cycle[mask] = 6 * (-1)**(len(selected)-1) * total
        assert cycle[mask] == connected(mask)

    @cache
    def cycle_moment(mask):
        if not mask:
            return Fraction(1)
        first = mask & -mask
        return sum(cycle[s] * cycle_moment(mask ^ s) for s in masks(mask) if s & first)

    assert all(cycle_moment(mask) == moment(6, mask) for mask in masks(full))
    print(f"{full} connected subsets through order {n}, {orders} tagged cyclic orders,"
          f" {full+1} moments from cycle partitions: PASS"
          " (including repeated sites, 2^4 AP Wilson determinant)")

if __name__ == "__main__":
    run()
