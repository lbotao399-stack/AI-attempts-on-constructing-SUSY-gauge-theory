"""Bound every single-link vacuum ratio from certified point-source solves."""
import base64
from fractions import Fraction
import lzma
import math
from pathlib import Path
import zlib

HERE = Path(__file__).resolve().parent


def sqrt_upper(value):
    if not value:
        return Fraction(0)
    scale = 1 << 80
    lower = math.isqrt(value.numerator * scale**2 // value.denominator)
    return Fraction(lower + 1, scale)


def operator_upper(flat, errors, size=12):
    # Decimal output with 17 significant digits round-trips the binary64 iterate.
    values = [Fraction(float(s)) for s in flat]
    assert len(values) == 2*size**2 and set(errors) == set(range(size))
    columns = [[(values[2*(size*i+j)], values[2*(size*i+j)+1]) for i in range(size)]
               for j in range(size)]
    norms = []
    for u in columns:
        total = Fraction(0)
        for v in columns:
            re = sum(x*a+y*b for (x,y), (a,b) in zip(u,v))
            im = sum(x*b-y*a for (x,y), (a,b) in zip(u,v))
            total += sqrt_upper(re*re + im*im)
        norms.append(total)
    # The Hermitian Gram spectral radius is at most its maximum absolute row sum.
    return sqrt_upper(max(norms)) + sqrt_upper(sum(e*e for e in errors.values()))


def replay(path):
    records = {}
    with lzma.open(path, 'rb') as stream:
        for line in stream:
            packed, crc = line.split()
            raw = zlib.decompress(base64.b64decode(packed, validate=True))
            assert zlib.crc32(raw) == int(crc)
            pairs = raw.split(b'field ')[1:]
            assert len(pairs) == 2
            group = {}
            gaps = []
            for body in pairs:
                header, *rows = body.decode().splitlines()
                side, seed, hot, sweep = map(int, header.split()[:4])
                mass = float(header.split()[4])
                assert abs(mass) == 1/2592 and mass not in group
                local, errors, gap, bond = None, {}, None, None
                for row in rows:
                    tag, *values = row.split()
                    if tag == 'bond_local':
                        assert local is None
                        local = values
                    elif tag == 'bond_column_error':
                        col = int(values[0])
                        assert col not in errors
                        error = Fraction(float.fromhex(values[1]))
                        assert 0 <= error < Fraction(1, 10**6)
                        errors[col] = error
                    elif tag == 'spatial_gap':
                        gap = Fraction(float.fromhex(values[0]))
                    elif tag == 'bond':
                        bond = int(values[0])
                assert gap is not None and gap > Fraction(1, 2592)
                assert bond == side*(seed % side**3) + side-2
                gaps.append(gap)
                key = (side, seed, hot, sweep, bond)
                group[mass] = (key, operator_upper(local, errors))
            assert len(set(gaps)) == 1
            plus, minus = (group[m] for m in (1/2592,-1/2592))
            assert plus[0] == minus[0] and plus[0] not in records
            records[plus[0]] = max(plus[1], minus[1])
    assert records
    for key, bound in sorted(records.items()):
        print(key, 'norm <', math.ceil(bound*10**6), '/ 1000000')
    return records


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    args = parser.parse_args()
    replay(args.data)
