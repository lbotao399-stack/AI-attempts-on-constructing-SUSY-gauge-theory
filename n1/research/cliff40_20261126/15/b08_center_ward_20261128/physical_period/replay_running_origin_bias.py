"""Check full time orbits before forming the independent two-history Ward products."""
from fractions import Fraction as F
from pathlib import Path
import lzma
import sys

from replay_mass_curve import add, minus, mul_const
from replay_orbits import coefficients
from replay_running_rows import products, read


HERE = Path(__file__).resolve().parent
ROW_ERROR = F(1, 2**43)


def enlarge(row):
    return tuple(tuple(x+(-ROW_ERROR if j%2==0 else ROW_ERROR)
                       for j, x in enumerate(channel)) for channel in row)


def bounds_in_units(value, scale=10**18):
    lo, hi = value
    return lo*scale//1, -(-hi*scale//1)


def bernstein(coeff, theta):
    a, b, c = coeff
    return add(add(mul_const(a, (1-theta)**2), mul_const(b, theta*(1-theta))),
               mul_const(c, theta**2))


def classify(coeff):
    # Monotonicity follows from the endpoint derivatives, linear in theta.
    a, b, c = coeff
    slopes = [minus(b, mul_const(a, 2)), minus(mul_const(c, 2), b)]
    print('coefficient intervals', *(bounds_in_units(v) for v in coeff),
          'derivative endpoints', *(bounds_in_units(v) for v in slopes))
    cells = []
    # The Bernstein control points for each closed subinterval are its two
    # endpoint values and f(left) + (right-left)*f'(left)/2.
    for j in range(1000):
        left, right = F(j,1000), F(j+1,1000)
        slope = add(mul_const(slopes[0],1-left),mul_const(slopes[1],left))
        mid = add(bernstein(coeff,left),mul_const(slope,(right-left)/2))
        points = [bernstein(coeff,left),mid,bernstein(coeff,right)]
        sign = '+' if min(p[0] for p in points)>0 else '-' if max(p[1] for p in points)<0 else '?'
        if cells and sign==cells[-1][2]:
            cells[-1]=(cells[-1][0],j+1,sign)
        else:
            cells.append((j,j+1,sign))
    print('theta in thousandths:',cells)
    return cells, slopes


def replay(paths):
    data = read(paths)
    assert set(data)=={(n,h,s) for n in (36,45) for h in (0,1) for s in (-1,1)}
    floors = {}
    for path in paths:
        for line in lzma.decompress(path.read_bytes()).splitlines():
            if line.startswith(b'running_field '):
                _,n,seed,hot,sweeps,origin,lo,hi,floor=line.split()
                key = int(n), int(hot)
                assert floors.setdefault(key,floor)==floor
                assert F(float.fromhex(floor.decode()))>F(1,20)
    assert len(floors)==4
    # Strict signs, in the order (numerator, denominator).
    signs = {(36,0):(1,1), (36,1):(-1,-1), (45,0):(-1,-1), (45,1):(1,-1)}
    result = {}
    for (n,hot,sign), origins in sorted(data.items()):
        assert set(origins)==set(range(n))
        mean = enlarge(tuple(tuple(sum(row[ch][j] for row in origins.values())/n
                                   for j in range(4)) for ch in range(3)))
        den, num = products(mean)
        for interval, required in zip((num,den), signs[n,hot]):
            assert mul_const(interval, required)[0] > 0
        print(n,hot,sign,'P',bounds_in_units(num),'D',bounds_in_units(den))
        result[n,hot,sign] = (num,den)
        if (n,hot)==(45,1):
            anchored = enlarge(origins[0])
            for channel in (2,0):
                print('P' if channel==2 else 'D','at mass sign',sign)
                cells, slopes = classify(coefficients(mean,anchored,channel))
                if (channel, sign)==(2,-1):
                    assert cells==[(0,109,'+'),(109,110,'?'),(110,1000,'-')]
                    assert all(hi < 0 for lo, hi in slopes)
                else:
                    expected = '+' if channel==2 else '-'
                    assert cells==[(0,1000,expected)]
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable all certificate checks")
    paths = list(map(Path,sys.argv[1:])) or [HERE/'ward_running_pilot.xz', HERE/'ward_running_orbit.xz']
    replay(paths)
