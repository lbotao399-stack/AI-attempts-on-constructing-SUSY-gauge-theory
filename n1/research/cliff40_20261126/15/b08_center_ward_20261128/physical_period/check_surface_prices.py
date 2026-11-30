"""Check both center-price iterations against exact noncommuting quaternion fields."""
import itertools
import os
from fractions import Fraction
from pathlib import Path
import random
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def product(a, b):
    w, x, y, z = a
    r, i, j, k = b
    return (w*r-x*i-y*j-z*k, w*i+x*r+y*k-z*j,
            w*j+y*r+z*i-x*k, w*k+z*r+x*j-y*i)


def conjugate(q):
    return q[0], -q[1], -q[2], -q[3]


def exact(side, links, rounds, transfer):
    sites = list(itertools.product(range(side), repeat=4))
    directions = range(4)

    def shift(site, axis):
        return tuple((v+int(k==axis)) % side for k, v in enumerate(site))

    def face(site, i, j):
        return site, min(i,j), max(i,j)

    prices = {}
    for x in sites:
        for i,j in itertools.combinations(directions,2):
            q = product(links[x,i], links[shift(x,i),j])
            q = product(q, conjugate(links[shift(x,j),i]))
            q = product(q, conjugate(links[x,j]))
            prices[face(x,i,j)] = Fraction(q[0],16)
    prices0 = prices.copy()
    energy = sum(1-v for v in prices.values())
    cubes = []
    for x in sites:
        for triple in itertools.combinations(directions,3):
            boundary = []
            for k in triple:
                i,j = sorted(set(triple)-{k})
                boundary.extend((face(x,i,j),face(shift(x,k),i,j)))
            cubes.append(boundary)
    bond_sums = dict.fromkeys(links, Fraction())
    for (x,i,j), price in prices.items():
        for bond in ((x,i),(shift(x,j),i),(x,j),(shift(x,i),j)):
            bond_sums[bond] += price
    initial = (min(prices.values()),
               min(sum(sorted(prices[f] for f in cube)[:2])/2 for cube in cubes),
               min(bond_sums.values()))
    counts = sum(v<0 for v in prices.values()), sum(v<=0 for v in prices.values())
    minima = []
    for _ in range(rounds):
        result = dict.fromkeys(prices, Fraction())
        for cube in cubes:
            order = sorted(cube, key=prices.__getitem__)
            delta = (prices[order[1]] - prices[order[0]])/2
            for f in cube:
                if transfer:
                    share = prices[f] + (delta if f == order[0] else -delta)
                else:
                    share = (prices[f] + min(prices[g] for g in cube if g != f))/2
                result[f] += share/4
        prices = result
        minima.append(min(prices.values()))
    sheet_minimum = min(sum(prices0[x,0,i] for x in sites if x[0]==time and x[i]==coord)
                        for i in (1,2,3) for time in range(side) for coord in range(side))
    return initial, counts, minima, energy, sheet_minimum


def run():
    driver = """
#define main center_command
#include "center_lift_check.cpp"
#undef main
int main(int argc, char** argv) {
    int side = std::stoi(argv[1]);
    Lattice lattice(side, 0, false);
    std::ifstream input(argv[2], std::ios::binary);
    for (auto& site : lattice.link)
        for (auto& q : site)
            if (!input.read(reinterpret_cast<char*>(&q), sizeof(q))) return 1;
    check(lattice);
    return 0;
}
"""
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        src = root/'fixture.cpp'
        src.write_text(driver)
        exe = root/'fixture'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O2','-fno-fast-math',
                        '-ffp-contract=off','-I',str(HERE),str(src),'-o',str(exe)],check=True)
        for n in (3,4):
            rng = random.Random(n)
            units = [(2,0,0,0),(0,2,0,0),(0,0,-2,0),*itertools.product((-1,1),repeat=4)]
            links = {}
            data = bytearray()
            for index in range(n**4):
                x = tuple(index//n**i % n for i in range(4))
                for direction in range(4):
                    q = rng.choice(units)
                    links[x,direction] = q
                    data.extend(struct.pack('=4d',*(v/2 for v in q)))
            (root/'links').write_bytes(data)
            for transfer in (False,True):
                env = dict(os.environ, WARD_SURFACE_ROUNDS='4', WARD_WILSON_ENERGY='1', WARD_PARALLEL_SHEETS='1')
                env.pop('WARD_SURFACE_TRANSFER',None)
                if transfer:
                    env['WARD_SURFACE_TRANSFER'] = '1'
                rows = subprocess.check_output([str(exe),str(n),str(root/'links')],env=env,
                                               text=True).splitlines()
                initial,counts,minima,energy,sheet = exact(n,links,4,transfer)
                label,number,area,price=rows.pop(1).split()
                assert (label,int(number),int(area)) == ('parallel_sheet_lower',3*n*n,n*n)
                lo_sheet = Fraction(float.fromhex(price))
                assert lo_sheet <= sheet < lo_sheet + Fraction(1,10**11)
                name,lo,hi=rows.pop(1).split()
                assert name=='plaquette_energy'
                lower,upper=map(lambda v: Fraction(float.fromhex(v)),(lo,hi))
                assert lower<=energy<=upper and upper-lower<Fraction(1,10**7)
                fields = rows[0].split()
                assert fields[::2] == ['face','cube_pair','bond_sum','nonpositive_lower']
                assert counts[0] <= int(fields[-1]) <= counts[1]
                tag = 'surface_transfer' if transfer else 'surface_price'
                assert [row.split()[:2] for row in rows[1:]] == [[tag,str(i)] for i in (1,2,4)]
                expected = [*initial,*(minima[i-1] for i in (1,2,4))]
                native = [*fields[1:6:2],*(row.split()[2] for row in rows[1:])]
                for value,target in zip(native,expected,strict=True):
                    lower = Fraction(float.fromhex(value))
                    assert lower <= target < lower + Fraction(1,10**11), (lower,target)
                assert initial[0] == -1 and counts[0] > 0
    print('Both cube-price updates enclose exact signed non-Abelian fixtures on 3^4 and 4^4.')


if __name__ == '__main__':
    run()
