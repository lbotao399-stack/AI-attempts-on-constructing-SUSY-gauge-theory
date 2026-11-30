"""Independent integer replay for temporal-column and diagonal-cover records."""
from fractions import Fraction
from pathlib import Path
import argparse
import lzma

SCALE = 2**20
SIDES = (36, 45, 54, 72, 81, 90, 108)


def log_bounds(n):
    """Enclose each positive atanh series after sixteen terms."""
    def series(x):
        v = (x-1)/(x+1)
        lower = sum(2*v**(2*k+1)/(2*k+1) for k in range(16))
        return lower, lower+2*v**33/(33*(1-v*v))
    power = n.bit_length()-1
    log_two, tail = series(Fraction(2)), series(Fraction(n, 2**power))
    return tuple(power*log_two[i]+tail[i] for i in range(2))


def angular_test(g, k, radius):
    """Compare the angular perturbation bound with the required massless floor k."""
    difference = g-k-3*radius**2/2
    return difference > 0 and difference**2 > radius**2*k*(6-g)


def radius_millionths(g, k):
    if g <= k:
        return None
    lo, hi = 0, 2*10**6
    while hi-lo > 1:
        middle = (lo+hi)//2
        if angular_test(g, k, Fraction(middle, 10**6)):
            lo = middle
        else:
            hi = middle
    return lo


def positive_cycle_pivots(values, floor):
    """Bordered LDL for the scalar cycle half a quantum below the reported floor."""
    n = len(values)
    diagonal = [Fraction(2*(SCALE+v-floor)+1) for v in values]
    pivot, last, border = diagonal[0], diagonal[-1], Fraction(-SCALE)
    for k in range(n-2):
        assert pivot > 0
        last -= border**2/pivot
        border = (-SCALE if k+1 == n-2 else 0) + SCALE*border/pivot
        pivot = diagonal[k+1] - SCALE**2/pivot
    assert pivot > 0 and last-border**2/pivot > 0


def read_records(paths):
    records = {}
    for path in paths:
        raw = path.read_bytes()
        if path.suffix == ".xz":
            raw = lzma.decompress(raw)
        lines = iter(raw.decode("ascii").splitlines())
        for header in lines:
            tags = header.split()
            offset = None
            if tags[0] == "tiling":
                offset, tags = int(tags[1]), tags[2:]
            assert tags[0] == "tubes"
            n, seed, hot, sweeps, side, columns, worst, bound = map(int, tags[1:])
            assert n in SIDES and hot in (0,1) and n % side == 0
            assert seed == 30000000+100*n+hot and sweeps == 48
            assert 0 <= worst < columns == (n//side)**3
            assert offset is None or 0 <= offset < side
            values, witness = [], []
            for t in range(n):
                name, time, v, w = next(lines).split()
                assert name == "tube_row" and int(time) == t
                assert 0 <= int(v) <= SCALE//2 and 1 <= int(w) <= 2**27
                values.append(int(v))
                witness.append(int(w))
            ratios = []
            for t in range(n):
                neighbors = witness[t-1]+witness[(t+1) % n]
                ratios.append(SCALE+values[t]-Fraction(SCALE*neighbors, 2*witness[t]))
            assert bound == max(min(values), min(ratios)//1)
            positive_cycle_pivots(values, bound)
            group = records.setdefault((offset is not None,n,hot,side), {})
            assert offset not in group
            group[offset] = bound
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs="*", type=Path)
    args = parser.parse_args()
    physical = Path(__file__).resolve().parents[1]/"physical_period"
    if not args.archives:
        args.archives = [physical/"neumann_tubes.xz", physical/"neumann_diagonal.xz"]
    records = read_records(args.archives)
    assert {key[0] for key in records} == {False, True}
    full = {(n,h) for n in SIDES for h in (0,1)}
    for diagonal in {key[0] for key in records}:
        assert {(n,h) for mode,n,h,s in records if mode == diagonal} == full
    for (diagonal,n,hot,side), shifts in sorted(records.items()):
        assert set(shifts) == (set(range(side)) if diagonal else {None})
        if diagonal:
            for x in range(n):
                y = (x+1) % n
                same_box = sum((x-offset) % n//side == (y-offset) % n//side
                               for offset in range(side))
                assert same_box == side-1
        floor = Fraction(sum(shifts.values()), len(shifts)*SCALE)
        log_lo, log_hi = log_bounds(n)
        beta = 4*log_lo
        required = Fraction(1,215)+Fraction(12,25)/beta
        if (diagonal and n != 81) or (not diagonal and n in (45,54)):
            assert floor > required
            if diagonal:
                assert angular_test(floor, required, Fraction(3,160))
        else:
            assert 4*log_hi*(floor-Fraction(1,215)) < Fraction(12,25)
        endpoint_units = 100000*beta*(floor-Fraction(1,215))//1
        assert endpoint_units == 400000*log_hi*(floor-Fraction(1,215))//1
        print("diagonal" if diagonal else "unshifted", n, hot, side,
              floor, endpoint_units, radius_millionths(floor, required))
    assert log_bounds(36)[0]>Fraction(71,20)
    assert angular_test(Fraction(1), Fraction(1,26), Fraction(2,3))


if __name__ == "__main__":
    main()
