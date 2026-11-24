"""Integer Q8 check of the marked-cycle cancellation, including the empty marginal."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path

fixture = run_path(str(Path(__file__).with_name("verify_compact_cycle_gluing.py")))
group, inv, mul = (fixture[key] for key in ("group", "inv", "mul"))


def exact_marked_components(probes, peaks):
    size = len(probes)
    # Mark is the indicator that directed edge 0 aligns with its fine-history peak.
    # Every summed K/D/c term has common density denominator 4^size.
    unmarked = size - 1
    full = (1 << unmarked) - 1
    values = [[0, 0] for _ in range(full + 1)]
    all_k = [0, 0]
    for h in product(group, repeat=size):
        alignment = []
        for i, (v, peak) in enumerate(zip(probes, peaks)):
            rotated = mul(mul(h[i], v), inv(h[(i + 1) % size]))
            alignment.append(rotated == peak)
        k0 = 1 + 24 * alignment[0]
        for mask in range(full + 1):
            term = k0
            for i in range(unmarked):
                if mask >> i & 1:
                    term *= 24 * alignment[i + 1]
            values[mask][0] += term
            values[mask][1] += term * alignment[0]
        term = k0
        for a in alignment[1:]:
            term *= 1 + 24 * a
        all_k[0] += term
        all_k[1] += term * alignment[0]

    denominator = 8 ** size * 4 ** size
    for component in range(2):
        assert sum(row[component] for row in values) == all_k[component]
        # Integrating the marked edge with its Boltzmann weight gives
        # 1 or 25/32 at first mark degree, respectively.
        marked_edge = (Fraction(1), Fraction(25, 32))[component]
        for mask in range(full):
            independent = marked_edge * Fraction(3, 4) ** mask.bit_count()
            independent *= Fraction(1, 4) ** (unmarked - mask.bit_count())
            assert Fraction(values[mask][component], denominator) == independent
        difference = Fraction(all_k[component], denominator) - marked_edge
        full_difference = (Fraction(values[full][component], denominator)
                           - marked_edge * Fraction(3, 4) ** unmarked)
        assert difference == full_difference


if __name__ == '__main__':
    for size in (3, 4):
        for case in range(3):
            probes = tuple(group[(i * 2 + case) % 8] for i in range(size))
            peaks = tuple(group[(i * 3) % 8] for i in range(size))
            exact_marked_components(probes, peaks)
    print('6 Q8 marked cycles: 2 exact mark coefficients per cycle; '
          'all proper remainder subsets cancel against their true empty marginals')
