"""Certified signed Ward odds from temporal column archives, preserving the two spin projections."""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
import lzma
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "physical_period"))
from column_fibers import read, sites
from replay_bond import sqrt_upper
from replay_fibers import by_tag, solutions
from replay_periods import determinant


SCALE = 1 << 90


def upward(x):
    return -((-x.numerator * SCALE) // x.denominator)


def first_order_bounds(path, fields):
    result = {}
    reference = Path(__file__).resolve().parents[1] / 'physical_period' / 'plaquette_energies.json'
    digests = {}
    for entry in json.loads(reference.read_text()).values():
        lines = entry.splitlines()
        digests[tuple(map(int, lines[0].split()[1:5]))] = lines[1].split()[-1]
    for body in lzma.decompress(path.read_bytes()).decode().split('column ')[1:]:
        record, *parts = body.split('field ')
        for sign, part in zip((1, -1), parts):
            header, *rows = part.splitlines()
            n, seed, hot, sweep = map(int, header.split()[:4])
            assert record.split()[1] == digests[n, seed, hot, sweep]
            key = (n, seed, hot, sweep, sign)
            tags = by_tag(rows)
            site = int(tags['bond'][0][0])
            _, _, source, sink, _, gap = fields[key][site]
            source_errors = solutions(tags['cert_residual'], 4, 1)
            errors = solutions(tags['bond_column_error'], 12, 1)
            sink_entries = solutions(tags['bond_sink_upper'], 12, 12)
            data = [Fraction(float(x)) for x in tags['bond_source'][0]]
            row_norm = 12 * sqrt_upper(Fraction(n**3))
            first = [[Fraction(0) for _ in range(4)] for _ in range(3)]
            for sector in range(4):
                indices = range(3*sector, 3*sector+3)
                column_error = sqrt_upper(sum(errors[i][0]**2 for i in indices))
                for s in range(4):
                    size = sqrt_upper(sum(data[8*i+2*s+k]**2 for i in indices for k in (0, 1)))
                    size += source_errors[s][0]/gap
                    for ch in range(3):
                        readout = sqrt_upper(sum(sink_entries[i][4*ch+s]**2 for i in indices))
                        first[ch][s] += 2*size*(readout + row_norm*column_error)
            result[key, site] = [[min(first[ch][s], 2*sink[4*ch+s]*source[s])
                                  for s in range(4)] for ch in range(3)]
    return result


def spin_rows(columns, selected, first, key):
    # Integers in the nonnegative iteration are in units of 2^-90.
    hopping = [[upward(2 * (columns[j][0][i] + columns[j][1])) for j in selected] for i in selected]
    q = Fraction(max(map(sum, hopping)), SCALE)
    assert q < 1
    radii = [[Fraction(0), Fraction(0)] for _ in range(3)]
    for spin in range(4):
        source = [upward(2 * columns[j][2][spin]) for j in selected]
        bound = source[:]
        for _ in range(8):
            bound = [a - (-sum(k * v for k, v in zip(row, bound)) // SCALE)
                     for a, row in zip(source, hopping)]
        tail = Fraction(max(source), SCALE) * q**9 / (1-q)
        for ch in range(3):
            radii[ch][spin//2] += sum(first[key, j][ch][spin] +
                (Fraction(v-a, SCALE) + tail) * columns[j][3][4*ch+spin]
                for j, v, a in zip(selected, bound, source))
    rows = []
    for ch in range(3):
        lo, hi, vlo, vhi = [(min if k % 2 else max)(columns[j][4][ch][k] for j in selected)
                             for k in range(4)]
        assert lo <= hi and vlo <= vhi
        plus, minus = radii[ch]
        rows.append(((lo+vlo)/2-plus, (hi+vhi)/2+plus,
                     (lo-vhi)/2-minus, (hi-vlo)/2+minus))
    return q, rows


def original_products(rows):
    # det(U,V) in the original two traces equals -2 det(U,V) in the half traces.
    den = determinant(rows[0], rows[1])
    num = determinant(rows[2], rows[1])
    return (-2*den[1], -2*den[0]), (2*num[0], 2*num[1])


def interpolate(cold, hot, s):
    return [[(1-s)*a+s*b for a, b in zip(x, y)] for x, y in zip(cold, hot)]


def over_interval(cold, hot, left, right, cells=64):
    """Uniform interval in the normalized hot weight s=r/(1+r), including s=1."""
    endpoints = [interpolate(cold, hot, left+(right-left)*i/cells) for i in range(cells+1)]
    values = []
    for lrows, rrows in zip(endpoints, endpoints[1:]):
        hull = [[(min if i % 2 == 0 else max)(a, b)
                 for i, (a, b) in enumerate(zip(x, y))] for x, y in zip(lrows, rrows)]
        values.append(original_products(hull))
    return [(min(v[ch][0] for v in values), max(v[ch][1] for v in values)) for ch in range(2)]


def odds(r):
    return Fraction(r)/(1+Fraction(r))


def check_155(fields, first):
    # Zero-based positions in the emitter's four-line ordering, including its time skips.
    all_indices = {
        (36, 0): set(range(37))-{35}, (36, 1): set(range(39)),
        (39, 0): set(range(39))-{37}, (39, 1): set(range(42)),
    }
    exclude = {36: {0, 2, 3, 16, 17, 18, 30, 31, 32},
               39: {1, 2, 3, 16, 17, 20, 33, 34, 35}}
    unit = Fraction(1, 10**18)
    reports = {}
    for n in (36, 39):
        for sign in (-1, 1):
            samples = []
            for hot in (0, 1):
                seed = 16000320+2*(n==39)+hot
                key = (n, seed, hot, 8, sign)
                cols = fields[key]
                order = sites(n, seed)
                idx = all_indices[n, hot]
                assert all(order[i] in cols for i in idx)
                q, all_rows = spin_rows(cols, [order[i] for i in sorted(idx)], first, key)
                chosen = sorted(idx-exclude[n] if hot else idx)
                q2, selected_rows = spin_rows(cols, [order[i] for i in chosen], first, key) if hot else (q, all_rows)
                samples.append((all_rows, selected_rows))
                print(n, hot, sign, "bonds", len(idx), len(chosen),
                      "row majorants below", (1000*q).__floor__()+1, (1000*q2).__floor__()+1, "/1000")
            (cold, _), (hot, targeted) = samples
            if n == 36:
                den, num = over_interval(cold, hot, odds(0), odds(Fraction(1,256)))
                assert den[0] > 110000*unit and num[0] > 300*unit
                den, num = over_interval(cold, targeted, odds(0), odds(4), 512)
                assert den[0] > 1000*unit
                assert original_products(cold)[1][0] > 800*unit
                assert original_products(interpolate(cold, targeted, odds(4)))[1][1] < -700*unit
                assert original_products(targeted)[1][1] < 0
            else:
                den, num = over_interval(cold, hot, odds(Fraction(1,2)), odds(16), 512)
                assert den[0] > 1500*unit and num[0] > 11000*unit
                mixed = determinant(cold[2], targeted[1])[0] + determinant(targeted[2], cold[1])[0]
                assert min(original_products(cold)[1][0], mixed,
                           original_products(targeted)[1][0]) > 300*unit
                assert original_products(cold)[0][1] < 0
                assert original_products(interpolate(cold, targeted, odds(1)))[0][0] > 0
                assert original_products(targeted)[0][1] < 0
            reports[n, sign] = True
    assert len(reports) == 4
    print("Full selected sets, signed odds intervals, and both endpoint masses pass.")


def main(archive):
    fields = read(archive)
    first = first_order_bounds(archive, fields)
    unit = Fraction(1, 10**18)

    @lru_cache(None)
    def sample(n, sign, hot, indices):
        seed = 16000320 + 2*(n==39) + hot
        key = (n, seed, hot, 8, sign)
        order = sites(n, seed)
        return spin_rows(fields[key], [order[i] for i in indices], first, key)

    def coverage(n, hot):
        seed = 16000320 + 2*(n==39) + hot
        order = sites(n, seed)
        plus, minus = (fields[n, seed, hot, 8, sign] for sign in (1, -1))
        assert set(plus) == set(minus)
        return tuple(i for i, site in enumerate(order) if site in plus)

    prefixes = {(36, 0):50, (36, 1):51, (39, 0):51, (39, 1):54}
    if not all(set(range(count)) <= set(coverage(*key)) for key, count in prefixes.items()):
        check_155(fields, first)
        return

    cutoff = {36: ({0, 30}, {0, 1, 2, 3, 16, 17, 18, 30, 31, 32, 46, 47, 48}),
              39: (set(), {1, 2, 3, 4, 16, 17, 20, 32, 33, 34, 35, 49, 51})}
    for n in (36, 39):
        for sign in (-1, 1):
            full = []
            target = []
            for hot in (0, 1):
                present = coverage(n, hot)
                q, rows = sample(n, sign, hot, present)
                full.append(rows)
                idx = tuple(sorted(set(range(prefixes[n, hot])) - cutoff[n][hot]))
                _, rows = sample(n, sign, hot, idx)
                target.append(rows)
                print(n, hot, sign, "available", len(present), "targeted", len(idx),
                      "all-available q below", (1000*q).__floor__()+1, "/1000")
            if n == 36:
                den, _ = over_interval(*full, odds(0), odds(1))
                print("N36 all-available normalized denominator lower, 1e-18 units",
                      (den[0]/unit).__floor__())
                stable = [sample(n, sign, h, tuple(range(prefixes[n, h])))[1] for h in (0, 1)]
                assert over_interval(*stable, odds(0), odds(1))[0][0] > 45000*unit
                if sign < 0:
                    assert original_products(stable[0])[1][0] < 0
                    for j in range(50):
                        subset = tuple(i for i in range(50) if i != j)
                        assert original_products(sample(n, sign, 0, subset)[1])[1][0] < -1900*unit
                a = tuple(i for i in range(50) if i not in (15, 30))
                near = sample(n, sign, 0, a)[1], sample(n, sign, 1, tuple(range(51)))[1]
                d, p = over_interval(*near, odds(0), odds(Fraction(1,100)))
                assert d[0] > 100000*unit and p[0] > 1000*unit
                left, right = odds(Fraction(1,25)), odds(Fraction(15,4))
                d, _ = over_interval(*target, left, right, 512)
                assert d[0] > 5000*unit
                assert original_products(target[0])[1][0] > 1000*unit
                assert original_products(interpolate(*target, left))[1][0] > 300*unit
                assert original_products(interpolate(*target, right))[1][1] < -500*unit
                assert original_products(target[1])[1][1] < 0
                expanded_idx = tuple(sorted(set(range(51))-(cutoff[36][1]-{1})))
                expanded = target[0], sample(36, sign, 1, expanded_idx)[1]
                right = odds(Fraction(81,20))
                assert over_interval(*expanded, left, right, 1024)[0][0] > 250*unit
                assert original_products(interpolate(*expanded, left))[1][0] > 0
                assert original_products(interpolate(*expanded, right))[1][1] < -200*unit
                assert original_products(expanded[1])[1][1] < 0
            else:
                den, num = over_interval(*full, odds(Fraction(1,2)), odds(8), 256)
                print("N39 all-available normalized D, P lowers, 1e-18 units",
                      (den[0]/unit).__floor__(), (num[0]/unit).__floor__())
                stable = [sample(n, sign, h, tuple(range(prefixes[n, h])))[1] for h in (0, 1)]
                den, num = over_interval(*stable, odds(Fraction(1,2)), odds(12), 256)
                assert den[0] > 25000*unit and num[0] > 17000*unit
                cold, hot = target
                mixed = determinant(cold[2], hot[1])[0] + determinant(hot[2], cold[1])[0]
                assert min(original_products(cold)[1][0], mixed, original_products(hot)[1][0]) > 600*unit
                for r in (Fraction(1,20), 32):
                    assert original_products(interpolate(cold, hot, odds(r)))[0][1] < -50*unit
                for r in (Fraction(1,4), 24):
                    assert original_products(interpolate(cold, hot, odds(r)))[0][0] > 5000*unit
    print("Stable 206-column signed odds certificates passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions for interval certification.")
    main(args.archive)
