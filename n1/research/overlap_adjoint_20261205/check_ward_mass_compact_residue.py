"""Certified fixed-period massless weak-coupling Ward readings; requires python-flint."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from flint import acb, arb, ctx

PLANES = tuple(combinations(range(4), 2))  # time first, then the three spatial axes


def clifford_trace(indices):
    mask, sign = 0, 1
    for index in indices:
        if (mask >> (index + 1)).bit_count() % 2:
            sign = -sign
        mask ^= 1 << index
    return 0 if mask else 4 * sign


def spin_terms():
    """The positive Gaussian exponent gives +tr(L P gamma Q) in both channels."""
    terms = [[], []]
    for plane, (i, j) in enumerate(PLANES):
        for probe, source in enumerate(PLANES):
            for mu in range(4):
                c2 = clifford_trace((0, i, j, mu, *source))
                tau1 = clifford_trace((j, mu, *source)) if i == 0 else 0
                for channel, value in enumerate((c2, tau1)):
                    if value:
                        terms[channel].append((plane, probe, mu, value))
    return terms


def channels(period):
    if period < 6 or period % 6:
        raise ValueError("Use an integer period divisible by six, at least six.")
    t = period // 3
    result = [acb(0), acb(0)]
    terms = spin_terms()

    @lru_cache(maxsize=None)
    def trig(numerator, denominator):
        return (arb(numerator) / denominator).sin_cos_pi()

    def phase(numerator, denominator):
        sine, cosine = trig(numerator, denominator)
        return acb(cosine, sine)

    for spatial in combinations_with_replacement(range(period // 2 + 1), 3):
        permutations = 6 // prod(factorial(spatial.count(j)) for j in set(spatial))
        multiplicity = permutations * 2**sum(j not in (0, period//2) for j in spatial)
        cov = [[[acb(0) for _ in range(4)] for _ in range(2)] for _ in range(3)]
        fermion = [[acb(0) for _ in range(4)] for _ in range(3)]
        for time in range(period):
            # Gauge curls are at periodic midpoint momenta. First contract the
            # six-by-six Gram matrix with each spin trace, leaving four vector modes.
            modes = (time, *spatial)
            half = [trig(j, period) for j in modes]
            wave = [2*s for s, _ in half]
            norm = sum(x*x for x in wave)
            curl = [[arb(0) for _ in range(4)] for _ in PLANES]
            for plane, (i, j) in enumerate(PLANES):
                factor = half[i][1] * half[j][1]
                curl[plane][j], curl[plane][i] = factor * wave[i], -factor * wave[j]
            gram = [[(3 * sum(x*y for x, y in zip(left, right)) / norm if any(modes)
                      else arb(int(i == j))) for j, right in enumerate(curl)]
                    for i, left in enumerate(curl)]
            projected = [[arb(0) for _ in range(4)] for _ in range(2)]
            for channel, entries in enumerate(terms):
                for plane, probe, mu, coeff in entries:
                    projected[channel][mu] += coeff * gram[plane][probe]

            # The fermion temporal momentum has the original AP half-step.
            ap = [trig(2*time+1, period), *(trig(-2*j, period) for j in spatial)]
            sines = [s for s, _ in ap]
            b = sum(1-c for _, c in ap)
            radius = ((b-1)**2 + sum(s*s for s in sines)).sqrt()
            vector = [acb(0, -s / (radius+b-1)) for s in sines]
            for slot, clock in enumerate((t, t-1, t+1)):
                gauge_phase = phase(2*time*clock, period) / period
                ap_phase = phase((2*time+1)*clock, period) / period
                for mu in range(4):
                    fermion[slot][mu] += ap_phase * vector[mu]
                    for channel in range(2):
                        cov[slot][channel][mu] += gauge_phase * projected[channel][mu]
        for slot, weight in enumerate((1, -arb(1)/2, arb(1)/2)):
            channel = int(slot != 0)
            result[channel] += multiplicity * weight * sum(
                cov[slot][channel][mu] * fermion[slot][mu] for mu in range(4))
    # Multiply the undifferenced reading by N^4 and the centered difference by N^5;
    # the physical spatial momentum sum carries N^-3.
    c2, tau1 = result[0] * period, result[1] * period**2
    if not (c2.imag.contains(0) and tau1.imag.contains(0)):
        raise AssertionError("Nonreal Ward traces")
    if not (c2.real < 0 and (tau1.real < 0 if period == 6 else tau1.real > 0)):
        raise AssertionError(f"Signs unresolved at N={period}: {c2}, {tau1}")
    return c2.real, tau1.real


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("periods", nargs="*", type=int, default=[6, 12])
    args = parser.parse_args()
    ctx.prec = 128
    for n in args.periods:
        c2, tau1 = channels(n)
        # Integer outward bounds avoid formatting precision being read as a certificate.
        print(f"N={n}: {int(c2.lower().floor().unique_fmpz())} < N^4 c2/g^2 < "
              f"{int(c2.upper().ceil().unique_fmpz())}, "
              f"{int(tau1.lower().floor().unique_fmpz())} < N^5 tau1/g^2 < "
              f"{int(tau1.upper().ceil().unique_fmpz())} (ordered coefficients)")
