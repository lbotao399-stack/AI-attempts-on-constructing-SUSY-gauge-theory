"""Independent balanced-word and integer Dirac-matrix check of the two hopping orders."""
from itertools import combinations, product
from sympy.utilities.iterables import multiset_permutations
import numpy as np


def factors():
    eye = np.eye(2, dtype=np.int64)
    x = np.array([[0, 1], [1, 0]], dtype=np.int64)
    z = np.diag([1, -1])
    identity = np.eye(8, dtype=np.int64)
    gamma = []
    for triple in ((x,eye,eye), (z,x,eye), (z,z,x), (z,z,z)):
        gamma.append(np.kron(np.kron(triple[0],triple[1]),triple[2]))
    for a,b in product(range(4), repeat=2):
        assert np.array_equal(gamma[a]@gamma[b]+gamma[b]@gamma[a], (2 if a==b else 0)*identity)
    return {sign*(i+1):identity-sign*g for i,g in enumerate(gamma) for sign in [-1,1]}


def loop(order):
    hops=factors();planes=list(combinations(range(4),2));hessian=np.zeros((6,6),dtype=np.int64)
    closed=0;nonzero=0
    for counts in product(range(order//2+1), repeat=4):
        if sum(counts)!=order//2:continue
        steps=[s for i,c in enumerate(counts,1) for s in (i,-i) for _ in range(c)]
        for word in multiset_permutations(steps):
            closed+=1
            if any(word[i]==-word[i-1] for i in range(order)):continue
            spin=np.eye(8,dtype=np.int64); pos=[0]*4; area=np.zeros(6,dtype=np.int64)
            for step in word:
                axis=abs(step)-1; sign=1 if step>0 else -1
                for n,(i,j) in enumerate(planes):
                    if axis==j: area[n]+=sign*pos[i]
                pos[axis]+=sign;spin=spin@hops[step]
            # All nontrivial irreducible complex spin traces are duplicated in this real 8-D model.
            assert np.trace(spin)%2==0
            trace=int(np.trace(spin))//2;nonzero+=bool(trace)
            hessian-=trace*np.outer(area,area)
    assert np.array_equal(hessian, order*{4:16,6:1280}[order]*np.eye(6,dtype=np.int64))
    print(f'length={order}: {closed} closed, {nonzero} nonzero, full Hessian diagonal={hessian[0,0]//order}')


for length in (4,6):loop(length)
