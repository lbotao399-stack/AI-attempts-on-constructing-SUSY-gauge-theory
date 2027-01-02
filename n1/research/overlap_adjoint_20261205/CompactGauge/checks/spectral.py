"""Pair variation, degeneracy, centered private runs and flat graph checks."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite import exterior
from matrix import det, ident, kron, mul, sub, tr


def cofactor_lists():
    n = 6
    e = [[0,1],[-1,0]]
    v = [[((j+3)**(i+1)+i) % 11-4 for j in range(n)] for i in range(n)]
    rot = [[Q(3,5),Q(-4,5),0],[Q(4,5),Q(3,5),0],[0,0,1]]
    orient = ident(n)
    orient[2],orient[5] = orient[5],orient[2]
    for spectrum in [(0,0,1),(0,0,0),(2,2,3),(3,3,3)]:
        m = mul(orient,kron([[spectrum[i]*int(i==j) for j in range(3)]
                            for i in range(3)],e),tr(orient))
        direct = exterior(m,v)
        previous = None
        for u in [orient,mul(orient,kron(rot,ident(2)))]:
            vu, phase = mul(v,u), det(u)
            readings = {}
            for k in range(4):
                for labels in combinations(range(n),2*k):
                    flag = sum(1<<i for i in labels)
                    masses = {}
                    for pairs in combinations(range(3),k):
                        cols = [2*j+l for j in pairs for l in (0,1)]
                        value = (-1)**k*phase*prod(spectrum[j] for j in range(3) if j not in pairs)
                        atom = tuple(spectrum[j] for j in pairs)
                        masses[atom] = masses.get(atom,0)+value*det(sub(vu,labels,cols))
                    assert sum(masses.values()) == direct.get(flag,0)
                    if spectrum==(0,0,1) and k<2:
                        assert all(v==0 for v in masses.values())
                    readings[flag] = masses
            if previous is not None:
                assert previous==readings
            previous=readings


def component_graph():
    # Flat S3 on a triangle, subdividing the first edge once.
    group = list(permutations(range(3)))
    unit = group[0]
    def mul2(a,b):
        return tuple(a[j] for j in b)
    def rel(a,b):
        return mul2(a,tuple(b.index(j) for j in unit))
    multiplicities={}
    for x,y,z,w in product(group,repeat=4):
        xy,yz,zx = rel(x,y),rel(y,z),rel(z,x)
        assert mul2(rel(x,w),rel(w,y))==xy
        assert mul2(mul2(xy,yz),zx)==unit
        key=(xy,yz,zx)
        multiplicities[key]=multiplicities.get(key,0)+1
    assert len(multiplicities)==36 and set(multiplicities.values())=={36}


def centered_run():
    # Two full 2-digits after every possible parent. Verify no previous transverse overlap.
    for first in product(range(3),repeat=4):
        pos=[0]*4
        edges=[]
        for step,digits in ((9,first),(3,(2,)*4),(1,(2,)*4)):
            for vec in ((1,)*4,tuple(i-1 for i in digits)):
                for mu,d in enumerate(vec):
                    for _ in range(step*abs(d)):
                        old=tuple(pos)
                        pos[mu]+=d
                        edges.append(tuple(sorted([old,tuple(pos)])))
        assert edges.count(edges[-4])==1
        assert all(x%3==1 for x in edges[-4][0][1:])


if __name__=='__main__':
    cofactor_lists()
    component_graph()
    centered_run()
    print('Exact pair measures through degree 6, 1296 flat component frames, 81 centered prefixes.')

