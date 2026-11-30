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



def site_scalar_floor(values, n):
    """32 integer power steps and an exact positive-vector lower bound."""
    from array import array
    denom = 3*SCALE
    diagonal = [127*v+3*denom for v in values]
    maximum = max(diagonal)
    # With these checked magnitudes all trial and certificate integers fit in int64.
    assert min(values) > 0 and maximum < 2**25
    try:
        import numpy as np
    except ImportError:
        neighbors = []
        for stride in (1,n,n*n):
            for step in (-1,1):
                neighbors.append(array("I", (i + stride*(((i//stride+step) % n)
                                                          - (i//stride % n))
                                             for i in range(n**3))))
        witness = [2**26]*len(values)
        for iteration in range(33):
            nearby = [witness[a]+witness[b]+witness[c]+witness[d]+witness[e]+witness[f]
                      for a,b,c,d,e,f in zip(*neighbors)]
            if iteration == 32:
                return min((k*w-(denom//2)*total)//w
                           for k,w,total in zip(diagonal,witness,nearby))
            proposal = [(maximum-k)*w+(denom//2)*total
                        for k,w,total in zip(diagonal,witness,nearby)]
            shift = max(0, max(proposal).bit_length()-27)
            witness = [max(1, v >> shift) for v in proposal]
    else:
        diag = np.asarray(diagonal, dtype=np.int64).reshape(n,n,n)
        w = np.full_like(diag, 2**26)
        for iteration in range(33):
            near = sum(np.roll(w,step,axis) for axis in range(3) for step in (-1,1))
            if iteration == 32:
                return int(np.min((diag*w-(denom//2)*near)//w))
            proposal = (maximum-diag)*w+(denom//2)*near
            shift = max(0, int(proposal.max()).bit_length()-27)
            w = np.maximum(1, proposal >> shift)


def check_sitewise(path, diagonal_path):
    """Expand every column onto its sites and replay both period-81 bounds."""
    raw = lzma.decompress(path.read_bytes()).decode("ascii").splitlines()
    old = lzma.decompress(diagonal_path.read_bytes()).decode("ascii").splitlines()
    old_headers = {line: old[i+1:i+82] for i,line in enumerate(old)
                   if line.startswith("tiling ") and " tubes 81 " in line}
    log_lo, log_hi = log_bounds(81)
    seen = set()
    fields = ((137918,100877,14214601,250,13623262,19452721,4233),
              (322087,104562,17691613,2904,14311035,24502221,7988))
    cursor = 0
    while cursor < len(raw):
        minima = []
        for offset in range(3):
            header = raw[cursor]
            tag, j, method, n, seed, hot, sweeps, side, count, worst, value = header.split()
            j, n, seed, hot, sweeps, side, count, worst, value = map(
                int, (j,n,seed,hot,sweeps,side,count,worst,value))
            assert (tag,j,method,n,sweeps,side,count) == ("tiling",offset,"tubes",81,48,3,27**3)
            assert hot in (0,1) and seed == 30008100+hot
            assert raw[cursor+1:cursor+1+n] == old_headers[header]
            minima.append((worst,value))
            cursor += n+1
        tag, sn, sk, sh, ss, wi, sm = raw[cursor].split()
        assert tag == "site_floor" and tuple(map(int,(sn,sk,sh,ss))) == (n,seed,hot,side)
        assert hot not in seen
        seen.add(hot)
        cursor += 1
        sites = [0]*n**3
        for offset in range(side):
            tag, j, *values = raw[cursor].split()
            cursor += 1
            assert tag == "tile_values" and int(j) == offset
            values = [int(v) for v in values]
            assert len(values) == count and min(values)>0 and max(values)<=SCALE//2
            assert (values.index(min(values)), min(values)) == minima[offset]
            # Forward scatter of the boxes, independent of the producer's inverse site map.
            visited = bytearray(n**3)
            for index, value in enumerate(values):
                zz, rem = divmod(index, 27**2)
                yy, xx = divmod(rem, 27)
                for dz in range(side):
                    z = (offset+side*zz+dz) % n
                    for dy in range(side):
                        y = (offset+side*yy+dy) % n
                        for dx in range(side):
                            x = (offset+side*xx+dx) % n
                            idx = x+n*(y+n*z)
                            sites[idx] += value
                            visited[idx] += 1
            assert min(visited) == max(visited) == 1
        witness, minimum, direct_schur, direct_r, smoothed, improved_schur, improved_r = fields[hot]
        assert min(sites) == int(sm) == minimum and sites.count(minimum) == 1
        assert sites.index(minimum) == int(wi) == witness
        assert site_scalar_floor(sites,n) == smoothed
        for floor, r_units, schur_units in (
                (Fraction(minimum,3*SCALE), direct_r, direct_schur),
                (Fraction(smoothed,128*3*SCALE), improved_r, improved_schur)):
            hlo = floor-Fraction(12,25)/(4*log_lo)
            hhi = floor-Fraction(12,25)/(4*log_hi)
            assert 0 < hlo and 10**9*3*hlo//(1+hlo) == schur_units == 10**9*3*hhi//(1+hhi)
            assert 3*hlo/(1+hlo)>Fraction(1,72)
            assert radius_millionths(floor,Fraction(1,215)+Fraction(12,25)/(4*log_lo)) == r_units
        print("sitewise", n, hot, minimum, witness, direct_schur, direct_r,
              "spatial scalar", smoothed, improved_schur, improved_r)
    assert seen == {0,1}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs="*", type=Path)
    parser.add_argument("--site-archive", type=Path)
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
    check_sitewise(args.site_archive or physical/"neumann_site81.xz", physical/"neumann_diagonal.xz")


if __name__ == "__main__":
    main()
