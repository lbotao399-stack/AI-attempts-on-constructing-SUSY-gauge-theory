"""Compare doubled-cover intervals after averaging the two sampled time origins."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_winding import load_archive, read


def sheets(records, extent, start, origin):
    sectors = {}
    reference = None
    for mask, record in records.items():
        header, rows = read(record, extent, start, origin)
        if reference is None:
            reference = header
        assert header == reference
        sectors[int(mask) >> 1] = rows
    assert set(sectors) == set(range(8))
    result = {}
    for sheet, row in product(range(1, 8), sectors[0]):
        lower = upper = Fraction(0)
        for spin, values in sectors.items():
            left, right = values[row]
            if (spin & sheet).bit_count() % 2:
                left, right = -right, -left
            lower += left/8
            upper += right/8
        result[sheet, row] = (lower, upper)
    return result


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def difference(x, y):
    return x[0]-y[1], x[1]-y[0]


def times(x, y):
    values = [a*b for a, b in product(x, y)]
    return min(values), max(values)


def half(x):
    return x[0]/2, x[1]/2


def determinant(first, second):
    return difference(times(first[0], second[1]), times(first[1], second[0]))


def ward_columns(record, checked, n, hot, origin):
    mass_headers, planes = read(record, n, hot, origin)
    result = {}
    assert len(checked) == 6
    for index, header in enumerate(mass_headers):
        mass = 1 if float.fromhex(header[5]) > 0 else -1
        blocks = {}
        for spin in (-1, 1):
            def sink(lag, group):
                return add(planes[mass, lag, spin, group, "E"], planes[mass, lag, spin, group, "B"])
            electric = difference(sink(1, "E"), sink(-1, "E"))
            magnetic = difference(sink(1, "B"), sink(-1, "B"))
            blocks[spin] = (add(sink(0, "E"), sink(0, "B")), electric, difference(magnetic, electric))
        output = []
        for channel in range(3):
            plus, minus = blocks[1][channel], blocks[-1][channel]
            total, diff = add(plus, minus), difference(plus, minus)
            reconstructed = (diff, total) if channel == 0 else (half(total), half(diff))
            tag, ident, *entries = checked[3*index+channel].split()
            assert tag == "cert_row" and int(ident) == channel
            a, b, c, d = (Fraction(float.fromhex(x)) for x in entries)
            pairs = []
            for (lo, hi), (left, right) in zip(reconstructed, ((a, b), (c, d)), strict=True):
                pair = max(lo, left), min(hi, right)
                assert pair[0] <= pair[1]
                pairs.append(pair)
            output.append(pairs)
        result[mass] = output
    return result


def ward_signs(first_records, current, n, hot):
    patterns = {}
    for mask, record in current.items():
        original = first_records[mask]
        assert original["raw_sha256"] == record["origin0_raw_sha256"]
        first = ward_columns(original, record["origin0_ward_rows"], n, hot, 0)
        second = ward_columns(record, record["ward_rows"], n, hot, 1)
        for mass in (-1, 1):
            c, tau, s = [[half(add(a, b)) for a, b in zip(row, other, strict=True)]
                         for row, other in zip(first[mass], second[mass], strict=True)]
            intervals = determinant(tau, s), determinant(c, tau)
            sign = "".join("+" if lo > 0 else "-" if hi < 0 else "?" for lo, hi in intervals)
            patterns[mass, int(mask)] = sign
    return [tuple(patterns[mass, mask] for mask in range(1, 16, 2)) for mass in (-1, 1)]


def main():
    old = load_archive("spatial_masks36.json.xz",
                       "04e8474413c2c114dc493e4cbd162270e78ff8a8e088f99dcad0ad15d85f8fff")
    old += load_archive("spatial_masks_additional.json.xz",
                        "acb8ec6cb4cba610e735cf72a712a560f247f220735e775e4c82746ae330b9d4")
    ends = load_archive("matched_seams.json.xz",
                        "6ee9fb84c389621bf20fb3102030c4c77d5c0b7adcd5c3080fbc86d42604ffe4")
    previous = {}
    for history, end in zip(old, ends, strict=True):
        key = (history["N"], history["hot"])
        assert key == (end["N"], end["hot"])
        previous[key] = dict(history["profile"], **{"1": end["thermal"], "15": end["all_ap"]})
    data = load_archive("winding_origin1.json.xz",
                        "b9b3ee16eacd85f7d6e7be16e70f6c2f451a5dfc3b807fe13d898aef0cdf59bc")
    expected = {
        (36, 0): (169, 169, 167),
        (36, 1): (68, 210, 126),
        (45, 0): (185, 187, 148),
        (45, 1): (92, 205, 131),
        (48, 0): (135, 171, 165),
        (48, 1): (69, 184, 152),
    }
    assert [(record["N"], record["hot"]) for record in data] == list(expected)
    numerator_zeros, denominator_zeros = [], []
    unresolved = []
    for history in data:
        key = history["N"], history["hot"]
        assert history["origin"] == 1
        lower_mass, upper_mass = ward_signs(previous[key], history["profile"], *key)
        for mask, lower, upper in zip(range(1, 16, 2), lower_mass, upper_mass, strict=True):
            assert "?" not in lower + upper
            if lower[0] != upper[0]:
                numerator_zeros.append((*key, mask))
            if lower[1] != upper[1]:
                denominator_zeros.append((*key, mask))
        first = sheets(previous[key], *key, 0)
        second = sheets(history["profile"], *key, 1)
        assert first.keys() == second.keys() and len(first) == 336
        opposite = positive = negative = 0
        for row, (a, b) in first.items():
            c, d = second[row]
            opposite += b < 0 < c or d < 0 < a
            lo, hi = (a+c)/2, (b+d)/2
            positive += lo > 0
            negative += hi < 0
            if lo <= 0 <= hi:
                unresolved.append((key, row, lo, hi))
        assert (opposite, positive, negative) == expected[key]
        print(*key, opposite, positive, negative)

    scale = 77371252455336267181195264
    assert unresolved == [((45, 0), (7, (1, -1, -1, "B", "B")),
                           Fraction(-201481201451277, scale), Fraction(52149981548073, scale))]
    assert numerator_zeros == [(36, 0, 13), (45, 1, 1), (48, 0, 9)]
    assert denominator_zeros == [(36, 0, 11), (36, 0, 13), (45, 0, 1),
                                (45, 0, 3), (48, 1, 1), (48, 1, 15)]
    print("2015 two-origin sheet signs resolved, 1 enclosure contains zero")
    print("192 endpoint determinant signs resolved; 3 numerator and 6 denominator reversals")


if __name__ == "__main__":
    main()
