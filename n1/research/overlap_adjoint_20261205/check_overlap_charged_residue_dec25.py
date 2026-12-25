"""Independent-grid interval checks of the two-spin mass derivative, Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 2026-12-25.
Adapted from check_ward_mass_compact_residue.py at Git blob
3530ca9f24ba01bc737d5dae8b7e6358a44143a8. Requires python-flint.
Use all ordered spatial modes. Time is axis zero in the program.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, product

from flint import acb, arb, ctx

PLANES = tuple(combinations(range(4), 2))


def trace(word):
    mask, sign = 0, 1
    for index in word:
        if (mask >> (index + 1)).bit_count() % 2:
            sign = -sign
        mask ^= 1 << index
    return 0 if mask else 4 * sign


def tensors():
    # tau1, s1, tau2 derivative, s2 derivative, c2.
    # Slot 4 is the scalar from -K^2. The -K trace vanishes.
    out = [[] for _ in range(5)]
    for i, (j, l) in enumerate(PLANES):
        for b, probe in enumerate(PLANES):
            for u, m in enumerate(((0,), (1,), (2,), (3,), ())):
                for a, sink in enumerate(((l,) if j == 0 else None, (j, l, 0))):
                    if sink is None:
                        continue
                    first = trace(sink + m + probe)
                    second = trace((0,) + sink + m + probe)
                    assert (first if u == 4 else second) == 0
                    if first:
                        out[a].append((i, b, u, first))
                    if second:
                        out[a+2].append((i, b, u, second))
                c2 = trace((0, j, l) + m + probe)
                if c2:
                    assert u != 4
                    out[4].append((i, b, u, c2))
    return out


def verify(n, t):
    if n % 6 or not 3 <= t <= n // 3:
        raise ValueError("Require a multiple of six and 3 <= t <= N/3")
    terms = tensors()
    sums = [arb(0) for _ in terms]
    times = (t-1, t, t+1)

    @lru_cache(None)
    def trig(j, denom):
        return (arb(j) / denom).sin_cos_pi()

    def phase(num):
        s, c = trig(num, n)
        return acb(c, s) / n

    @lru_cache(None)
    def phase_table(p, ap):
        return [phase((2*p+ap)*s) for s in times]

    # Orbit counts are used only to accelerate the sum. Both curl and
    # spin contractions below precede any orbit multiplicity.
    orbits = {}
    for k in product(range(n), repeat=3):
        orbit = tuple(sorted(min(x, n-x) for x in k))
        orbits[orbit] = orbits.get(orbit, 0) + 1
    assert sum(orbits.values()) == n**3

    for k, count in orbits.items():
        cov = [[[[acb(0) for _ in range(5)] for _ in terms],
                [acb(0) for _ in range(5)]] for _ in times]
        for p in range(n):
            modes = (p, *k)
            half = [trig(j, n) for j in modes]
            wave = [2*s for s, _ in half]
            norm = sum(x*x for x in wave)
            curl = [[arb(0) for _ in range(4)] for _ in PLANES]
            for i, (j, l) in enumerate(PLANES):
                factor = half[j][1] * half[l][1]
                curl[i][l], curl[i][j] = factor * wave[j], -factor * wave[l]
            gram = [[(3 * sum(x*y for x, y in zip(left, right)) / norm if any(modes)
                      else arb(int(i == j))) for j, right in enumerate(curl)]
                    for i, left in enumerate(curl)]
            projection = [[arb(0) for _ in range(5)] for _ in terms]
            for a, entries in enumerate(terms):
                for i, b, u, value in entries:
                    projection[a][u] += value * gram[i][b]
            ap = [trig(2*p+1, n), *(trig(-2*j, n) for j in k)]
            w = sum(1-c for _, c in ap)-1
            s2 = sum(s*s for s, _ in ap)
            d = (w*w+s2).sqrt()+w
            values = [acb(0, -s/d) for s, _ in ap] + [acb(s2/(d*d))]
            assert values[4].real.overlaps(1-2*w/d)
            for a_time, (gphase, fphase) in enumerate(zip(phase_table(p, 0), phase_table(p, 1))):
                projected, fermion = cov[a_time]
                for u in range(5):
                    fermion[u] += fphase * values[u]
                    for a in range(5):
                        projected[a][u] += gphase * projection[a][u]
        values = []
        for projected, fermion in cov:
            row = [sum(x*y for x, y in zip(psi, fermion)) for psi in projected]
            assert all(x.imag.contains(0) for x in row)
            values.append([x.real for x in row])
        if k == (0, 0, 0):
            for s, row in zip(times, values):
                expected = [-24, 12, 24*(n-2*s), -36*(n-2*s), -36]
                assert all((x*n).contains(y) for x, y in zip(row, expected))
        for a in range(5):
            val = (values[2][a]-values[0][a])/2 if a != 4 else values[1][a]
            sums[a] += count * val / (n**3)

    tau1, s1, dtau2, ds2, c2 = sums
    slope = ds2*tau1 - s1*dtau2
    determinant = -c2*tau1
    assert all(x > 0 for x in (tau1, s1+tau1, -dtau2, ds2+dtau2, slope, determinant))
    assert slope.overlaps((ds2+dtau2)*tau1-(s1+tau1)*dtau2)

    def enclose(z):
        return f"({int(z.lower().floor().unique_fmpz())},{int(z.upper().ceil().unique_fmpz())})"

    print(f"N={n} t={t} t^9 P'/g^4 in {enclose(t**9*slope)}, "
          f"t^9 delta/g^4 in {enclose(t**9*determinant)}, "
          f"10^6 P'/delta in {enclose(10**6*slope/determinant)}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tests", nargs="*", default=["12:4", "18:5", "18:6", "24:8"])
    opts = parser.parse_args()
    ctx.prec = 160
    for case in opts.tests:
        verify(*map(int, case.split(":")))
