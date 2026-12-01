"""MSSM field content, anomaly traces and invariant polynomials by Weyl characters."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, product


@dataclass(frozen=True)
class Field:
    name: str
    copies: int
    color: int          # 1 fundamental, -1 antifundamental, 0 singlet
    weak_dimension: int
    y: int              # Craig's integer hypercharge y = 6Y
    odd: int            # matter parity (-1)^odd


FIELDS = (
    Field("Q", 3, 1, 2, 1, 1),
    Field("ubar", 3, -1, 1, -4, 1),
    Field("dbar", 3, -1, 1, 2, 1),
    Field("L", 3, 0, 2, -3, 1),
    Field("ebar", 3, 0, 1, 6, 1),
    Field("Hu", 1, 0, 2, 3, 0),
    Field("Hd", 1, 0, 2, -3, 0),
)
FUNDAMENTAL = ((1, 0), (0, 1), (-1, -1))
ZERO = (0, 0, 0, 0, 0)


def add(left, right):
    return (left[0] + right[0], left[1] + right[1], left[2] + right[2],
            left[3] + right[3], (left[4] + right[4]) % 2)


def components():
    result = []
    for field in FIELDS:
        colors = [(field.color * x, field.color * y) for x, y in FUNDAMENTAL]
        if field.color == 0:
            colors = [(0, 0)]
        weak_weights = (1, -1) if field.weak_dimension == 2 else (0,)
        for _, (x, y), weak in product(range(field.copies), colors, weak_weights):
            result.append((field.name, (x, y, weak, field.y, field.odd)))
    return result


def weyl_denominator():
    roots = [(v[0]-u[0], v[1]-u[1], 0, 0, 0) for u, v in combinations(FUNDAMENTAL, 2)]
    roots.append((0, 0, -2, 0, 0))
    denominator = Counter({ZERO: 1})
    for root in roots:
        shifted = {add(w, root): n for w, n in denominator.items()}
        denominator.subtract(shifted)
        denominator = Counter({w: n for w, n in denominator.items() if n})
    return denominator


def symmetric_characters(entries, degree):
    # Different flavor components are independent commuting variables.
    sectors = defaultdict(Counter)
    for monomial in combinations_with_replacement(entries, degree):
        weight = ZERO
        for _, component in monomial:
            weight = add(weight, component)
        species = tuple(name for name, _ in monomial)
        sectors[species][weight] += 1
    return sectors


def holomorphic_singlets(sectors, denominator):
    result = {}
    for species, character in sectors.items():
        parity = next(iter(character))[4]
        multiplicity = 0
        for (x, y, t, _, _), sign in denominator.items():
            multiplicity += sign * character[(-x, -y, -t, 0, parity)]
        if multiplicity:
            result[species] = (parity, multiplicity)
    return result


def invariant_forms(character, denominator):
    """Compute dim End_G by both the Weyl inner product and highest weights."""
    inner_product = 0
    alternating = Counter()
    for weight, multiplicity in character.items():
        for root, sign in denominator.items():
            shifted = add(weight, root)
            inner_product += sign * multiplicity * character[shifted]
            alternating[shifted] += sign * multiplicity
    # The color row lengths are (x,y,0). The weak highest weight is t.
    irreps = {w: n for w, n in alternating.items() if n and w[0] >= w[1] >= 0 and w[2] >= 0}
    dimension = 0
    for (x, y, t, _, _), n in irreps.items():
        assert n > 0
        dimension += n * (x-y+1) * (y+1) * (x+2) * (t+1) // 2
    assert dimension == sum(character.values())
    assert inner_product == sum(n*n for n in irreps.values())
    return inner_product


def forget_parity(character):
    combined = Counter()
    for (x, y, t, hypercharge, _), n in character.items():
        combined[(x, y, t, hypercharge, 0)] += n
    return combined


def check_anomalies():
    traces = Counter()
    doublets = 0
    for f in FIELDS:
        color_dim = 3 if f.color else 1
        weak_doublet = int(f.weak_dimension == 2)
        assert (2*f.color + 3*weak_doublet + f.y) % 6 == 0
        count = f.copies * color_dim * f.weak_dimension
        traces["SU(3)^3"] += f.copies * f.weak_dimension * f.color
        traces["SU(3)^2 y"] += f.copies * f.weak_dimension * abs(f.color) * f.y
        traces["SU(2)^2 y"] += f.copies * color_dim * weak_doublet * f.y
        traces["y^3"] += count * f.y**3
        traces["gravity^2 y"] += count * f.y
        doublets += f.copies * color_dim * weak_doublet
    assert all(n == 0 for n in traces.values()) and doublets == 14
    print("Anomaly traces:", dict(traces))
    print(f"{doublets} weak doublets. The adjoint wino adds 4 to the mod-two index.")


def main():
    check_anomalies()
    entries = components()
    assert len(entries) == 49
    denominator = weyl_denominator()
    assert len(denominator) == 12
    symmetric = symmetric_characters(entries, 2)
    expected = {
        ("Hu", "Hd"): (0, 1), ("L", "Hu"): (1, 3),
        ("Q", "ubar", "Hu"): (0, 9), ("Q", "dbar", "Hd"): (0, 9),
        ("L", "ebar", "Hd"): (0, 9), ("L", "L", "ebar"): (1, 9),
        ("Q", "dbar", "L"): (1, 27), ("ubar", "dbar", "dbar"): (1, 9),
    }
    bilinears = holomorphic_singlets(symmetric, denominator)
    cubics = holomorphic_singlets(symmetric_characters(entries, 3), denominator)
    assert {**bilinears, **cubics} == expected
    for name, sectors in (("bilinears", bilinears), ("cubics", cubics)):
        counts = [sum(n for p, n in sectors.values() if p == parity) for parity in (0, 1)]
        print(f"Holomorphic {name} (matter parity even, odd): {counts}")

    quadratic = Counter(weight for _, weight in entries)
    scalar_pairs = sum(symmetric.values(), Counter())
    assert sum(scalar_pairs.values()) == 49 * 50 // 2
    for degree, character, expected_counts in (
        ("(1,1)", quadratic, (53, 47)), ("(2,2)", scalar_pairs, (2509, 1987))
    ):
        all_forms = invariant_forms(forget_parity(character), denominator)
        even_forms = invariant_forms(character, denominator)
        assert (all_forms, even_forms) == expected_counts
        print(f"Real Hermitian scalar invariants {degree}: {even_forms} with matter parity,"
              f" {all_forms} with gauge symmetry alone")


if __name__ == "__main__":
    main()
