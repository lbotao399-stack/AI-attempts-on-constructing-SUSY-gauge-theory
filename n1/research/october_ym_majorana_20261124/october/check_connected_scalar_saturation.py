"""Exact checks of the spatial return, saturation sums, and connected cover."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def scalar_return(mass):
    return sum(Fraction(comb(6, j), 64) / (1 + mass + j) for j in range(7))


def weighted_site_sums():
    upper = Fraction(2, 7)
    mass_weight = Fraction(1, 64)
    row_weight = Fraction(1, 4096)
    row_cost = Fraction(19, 25)
    scalar = 4 * sum(comb(6, j) * upper**j * mass_weight**(6-j) for j in range(7))
    physical = 4 * (upper**6 + sum(
        comb(12, j) * row_cost**j * row_weight**(12-j) for j in range(12)
    ))
    assert scalar == 4 * (upper + mass_weight)**6
    assert 320 * scalar == Fraction(30267225703125, 31581162962944) < Fraction(97, 100)
    assert 320 * physical < Fraction(89, 100)
    color_weight = Fraction(4, 19)**3
    color = Fraction(19, 4) * (
        upper**6 + (row_cost**4 + 6*row_cost**2*color_weight**2 + color_weight**4)**3
        + (4*row_cost**3*color_weight + 4*row_cost*color_weight**3)**3 - row_cost**12
    )
    projected_sum = upper**6
    for counts in product(range(5), repeat=3):
        missing = sum(counts)
        if missing and len({count % 2 for count in counts}) == 1:
            choices = comb(4, counts[0]) * comb(4, counts[1]) * comb(4, counts[2])
            projected_sum += choices * row_cost**(12-missing) * color_weight**missing
    assert color == Fraction(19, 4) * projected_sum
    assert 320 * color < Fraction(99, 100)
    assert 2 * upper < row_cost**2
    assert scalar_return(0) == Fraction(127, 448)
    assert scalar_return(Fraction(-1, 2592)) < upper
    assert Fraction(2593, 2592) * upper < Fraction(1, 3)


def check_covers():
    side = 4
    sites = list(product(range(side), repeat=2))
    root = sites[0]

    def distance(a, b):
        return max(min(abs(x-y), side-abs(x-y)) for x, y in zip(a, b))

    neighbors = {x: [y for y in sites if distance(x, y) == 1] for x in sites}
    cases = 0
    for size in range(1, 6):
        for additional in combinations(sites[1:], size-1):
            support = {root, *additional}
            walk = []
            seen = set()

            def visit(site):
                walk.append(site)
                seen.add(site)
                for neighbor in neighbors[site]:
                    if neighbor in support and neighbor not in seen:
                        visit(neighbor)
                        walk.append(site)

            visit(root)
            if seen != support:
                continue
            assert len(walk) == 2 * size - 1
            for radius in (1, 2):
                width = 2 * radius + 1
                groups = [walk[i:i+width] for i in range(0, len(walk), width)]
                centers = {group[len(group)//2] for group in groups}
                assert len(centers) <= 1 + Fraction(size-1, radius)
                halo = {y for y in sites if any(distance(c, y) <= radius for c in centers)}
                assert support <= halo
                reachable = {root}
                for _ in halo:
                    reachable |= {y for x in reachable for y in neighbors[x] if y in halo}
                assert reachable == halo
                cases += 1
    return cases


if __name__ == "__main__":
    weighted_site_sums()
    print(f"Spatial return, three saturation sums, and {check_covers()} periodic support covers passed.")
