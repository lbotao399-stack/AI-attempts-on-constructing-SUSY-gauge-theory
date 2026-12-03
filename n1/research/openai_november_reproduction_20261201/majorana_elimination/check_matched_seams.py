"""Replay paired interval separation using exact dyadic endpoints."""
from fractions import Fraction
from itertools import product
import hashlib
import json
import lzma
from pathlib import Path


def endpoint(hexadecimal):
    return Fraction(float.fromhex(hexadecimal))


def signed_mass(n, sign):
    def log_bounds(x):
        t = (x-1)/(x+1)
        lower = 2*sum(t**i/i for i in range(1, 124, 2))
        return lower, lower + 2*t**125/(125*(1-t*t))
    k = n.bit_length()-1
    a, b = log_bounds(Fraction(2))
    c, d = log_bounds(Fraction(n, 2**k))
    lo, hi = Fraction(3,25)/(k*b+d), Fraction(3,25)/(k*a+c)
    return (lo,hi) if sign > 0 else (-hi,-lo)


def read(record, n, hot, expected_origin=0):
    rows = {}
    headers = []
    for line in record["rows"]:
        tag, *fields = line.split()
        if tag == "running_field":
            size, seed, start, sweep, origin = map(int, fields[:5])
            assert (size, seed, start, sweep, origin) == (n, 30000000+100*n+hot, hot, 48, expected_origin)
            lo, hi, floor = map(endpoint, fields[5:])
            sign = 1 if lo > 0 else -1
            a,b = signed_mass(n, sign)
            assert lo <= a <= b <= hi and floor > max(abs(lo), abs(hi))
            headers.append(fields)
        else:
            assert tag == "cert_plane_gram"
            mass, lag, spin, sink, source, *interval = fields
            assert (float(mass) > 0) == (sign > 0)
            key = (sign, int(lag), int(spin), sink, source)
            assert key not in rows
            low, high, imag_low, imag_high = map(endpoint, interval)
            assert low <= high and imag_low <= imag_high
            rows[key] = (low, high)
    expected = product((-1,1),(-1,0,1),(-1,1),("E","B"),("E","B"))
    assert sorted(rows) == sorted(expected) and len(headers)==2
    return headers, rows


def main():
    raw = Path(__file__).with_name("matched_seams.json.xz").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "6ee9fb84c389621bf20fb3102030c4c77d5c0b7adcd5c3080fbc86d42604ffe4"
    histories = json.loads(lzma.decompress(raw))
    assert [(item["N"],item["hot"]) for item in histories] == list(product((36,45,48),(0,1)))
    from math import ceil, floor
    magnetic = {(45,0):(-5124,-5111), (45,1):(-510343,-510331),
                (48,0):(-56313,-56295), (48,1):(-56904,-56887)}
    count, flips = 0, 0
    for item in histories:
        n, hot = item["N"], item["hot"]
        header, thermal = read(item["thermal"],n,hot)
        other_header, all_ap = read(item["all_ap"],n,hot)
        assert header == other_header
        if (n,hot) in magnetic:
            spin = -1 if n==45 else 1
            lo,hi = thermal[-1,-1,spin,"B","B"]
            assert (floor(10**12*lo),ceil(10**12*hi)) == magnetic[n,hot]
        opposite = 0
        for key, (l,u) in thermal.items():
            a,b = all_ap[key]
            assert max(a-u,l-b) > Fraction(1,2**31)
            opposite += u < 0 < a or b < 0 < l
        count += len(thermal)
        flips += opposite
        print(n, hot, len(thermal), opposite)
    assert (count,flips) == (288,100)
    print("288 separated real intervals; 100 opposite signs")


if __name__ == "__main__":
    main()
