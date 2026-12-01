"""Enclose the two-field spin projections over the whole bare-mass cap."""

import hashlib
import itertools
import lzma
import sys
from fractions import Fraction as Q
from math import comb, factorial, floor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_folded_plane_pilots import check_rows, number

RADIUS = Q(1, 2592)
# Temporal offset from N/3, spin, electric amplitude, magnetic amplitude.
WITNESS = {36: (-1, -1, 5, -4), 45: (0, -1, 5, -3), 48: (-1, 1, 0, 1)}


def quadratic(entries, shift, spin, electric, magnetic):
    terms = []
    for sink, a in zip("EB", (electric, magnetic)):
        for source, b in zip("EB", (electric, magnetic)):
            lo, hi = entries[shift, spin, sink, source]
            terms.append(sorted((a * b * lo, a * b * hi)))
    return tuple(sum(edge) / (electric**2 + magnetic**2) for edge in zip(*terms))


def load(path, endpoints):
    digest = (
        "266f07a6aad7bbfaf98ff53925d6bf41daa9556478548cc5bab9f0e26a679642"
        if endpoints
        else "c3a92e80c48d4e92abe460ae9b6865fa89791cbada043b8cd72cb4a80ca1f56a"
    )
    archive = path.read_bytes()
    assert hashlib.sha256(archive).hexdigest() == digest
    prefix, *records = lzma.decompress(archive).decode("ascii").split("running_field ")
    assert not prefix
    output = {}
    for record in records:
        header, *lines = record.splitlines()
        n, seed, hot, sweep, origin, low, high, gap = header.split()
        n, seed, hot, sweep, origin = map(int, (n, seed, hot, sweep, origin))
        assert n in WITNESS and hot in (0, 1) and seed == 30000000 + 100 * n + hot
        assert sweep == 48 and origin == 0
        nodes = (0, 5) if endpoints else (1, 2, 3, 4)
        (index,) = [
            j
            for j in nodes
            if number(low) <= RADIUS * (2 * Q(j, 5) - 1) <= number(high)
        ]
        entries = {}
        rows = {}
        for line in lines:
            if line.startswith("cert_row "):
                _, channel, *values = line.split()
                assert len(values) == 4 and int(channel) not in rows
                rows[int(channel)] = tuple(map(number, values))
            if not line.startswith("cert_plane_gram "):
                continue
            _, _, lag, spin, sink, source, lo, hi, imag_lo, imag_hi = line.split()
            key = int(lag), int(spin), sink, source
            assert (
                key not in entries
                and number(lo) <= number(hi)
                and number(imag_lo) <= 0 <= number(imag_hi)
            )
            entries[key] = number(lo), number(hi)
        lags = range(-(n // 3), n - n // 3) if endpoints else (-1, 0, 1)
        assert set(entries) == set(itertools.product(lags, (-1, 1), "EB", "EB"))
        assert sum(s.startswith("plane_solve ") for s in lines) == 4
        assert sum(s.startswith("cert_residual ") for s in lines) == 4
        check_rows(entries, rows)
        key = n, hot, index
        assert key not in output and number(gap) > RADIUS
        output[key] = number(gap), quadratic(entries, *WITNESS[n])
    return output


def basis(cell, node, pieces):
    # Lagrange basis at six nodes j/5 in the coordinate (cell+u)/pieces.
    power = [Q(1)]
    for j in range(6):
        if j == node:
            continue
        a, b = Q(5 * cell - j * pieces, pieces * (node - j)), Q(5, pieces * (node - j))
        power = [a * x + b * y for x, y in zip(power + [0], [0] + power)]
    # Bernstein coefficient of index k on u in [0,1].
    return [
        sum(power[i] * Q(comb(k, i), comb(5, i)) for i in range(k + 1))
        for k in range(6)
    ]


def certify(data):
    pieces = 32
    cells = [[basis(k, j, pieces) for j in range(6)] for k in range(pieces)]
    for k, cell in enumerate(cells):
        for i in range(6):
            assert sum(cell[j][i] for j in range(6)) == 1
            for degree in range(1, 6):
                # Every monomial through degree five is reproduced on this cell.
                expected = sum(
                    Q(
                        comb(degree, a) * k ** (degree - a) * comb(i, a),
                        pieces**degree * comb(5, a),
                    )
                    for a in range(min(i, degree) + 1)
                )
                assert sum(Q(j, 5) ** degree * cell[j][i] for j in range(6)) == expected
    for n in WITNESS:
        for hot in (0, 1):
            gaps, values = zip(*(data[n, hot, j] for j in range(6)))
            assert len(set(gaps)) == 1
            gap = gaps[0] - RADIUS
            assert gap - 16*Q(1,2**48) > Q(1,22)
            _, _, a, b = WITNESS[n]
            norm = 72 * Q((abs(a) + abs(b)) ** 2, a * a + b * b)
            remainder = norm / gap * (2 * RADIUS / gap) ** 6 * Q(factorial(5), 5**6)
            upper = (
                max(
                    sum(max(x * lo, x * hi) for x, (lo, hi) in zip(column, values))
                    for cell in cells
                    for column in zip(*cell)
                )
                + remainder
            )
            print(
                n,
                hot,
                "negative margin in units of 1e-12",
                floor(-(10**12) * upper),
                "uniform remainder below",
                -floor(-(10**12) * remainder),
            )
            claimed = {36: (1166635, 1220475), 45: (87645, 570509), 48: (43132, 124588)}
            assert upper < -Q(claimed[n][hot], 10**12)
            yield n, hot, upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    here = Path(__file__).resolve().parent
    data = load(here / "ward_cap_spin_pilots.xz", True)
    assert len(data) == 12
    nodes = load(here / "pilot_spin_interior.xz", False)
    assert len(nodes) == 24 and data.keys().isdisjoint(nodes)
    assert len(list(certify(data | nodes))) == 6
