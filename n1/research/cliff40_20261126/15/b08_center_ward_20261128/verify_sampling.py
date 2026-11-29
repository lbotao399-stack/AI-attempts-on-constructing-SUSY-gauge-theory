"""Check the exact attenuation threshold and Wilson trace identities on noncommuting links."""
from fractions import Fraction
from math import factorial
import numpy as np
from scipy.sparse import bsr_matrix, eye


def check(n):
    # A site-dependent signed-permutation SO(3) field gives exact integer/quarter traces.
    from itertools import product

    rng=np.random.default_rng(207+n)
    sigma=np.array([[[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]]])
    gamma=[np.diag([1,1,-1,-1])]
    for s in sigma:
        gamma.append(np.block([[np.zeros((2,2)),1j*s],[-1j*s,np.zeros((2,2))]]))
    coords=list(product(range(n),repeat=4));lookup={x:i for i,x in enumerate(coords)}
    rotations=np.empty((n**4,4,3,3))
    for row in rotations:
        for mu in range(4):
            r=np.eye(3)[rng.permutation(3)]*rng.choice((-1,1),3)
            if np.linalg.det(r)<0:r[0]*=-1
            row[mu]=r
    blocks=[];indices=[]
    for i,x in enumerate(coords):
        for mu in range(4):
            for sign in (1,-1):
                y=list(x);y[mu]=(y[mu]+sign)%n;j=lookup[tuple(y)]
                seam=-1 if mu==0 and ((sign==1 and x[0]==n-1) or (sign==-1 and x[0]==0)) else 1
                rot=rotations[i,mu] if sign==1 else rotations[j,mu].T
                blocks.append(seam*np.kron((np.eye(4)-sign*gamma[mu])/2,rot))
                indices.append(j)
    k=bsr_matrix((np.array(blocks),indices,np.arange(0,8*(n**4+1),8)),shape=(12*n**4,)*2).tocsr()
    s=(k+k.getH())/2
    kk=k.getH()@k
    assert s.diagonal().sum()==0 and kk.diagonal().sum()==4*len(coords)*12
    assert s.multiply(s.T).sum()==2*len(coords)*12 and s.multiply(kk.T).sum()==0


a=Fraction(1,2592);pairs=6*36**4
worst=(3*a/5)*(8*pairs-2*(8+a))**2/(pairs*((8+2*a)*((4+a)**2+4)+8*(4+a)))
assert worst==Fraction(10917226270059646394881,14042808314160456960)
assert worst>1118*Fraction(25,36)
assert sum(Fraction(25,36)**i/factorial(i) for i in range(5))>2
assert 2*(576/a)**2 < 2**43
for side in (4,5):check(side)
print("Exact underflow threshold and even/odd Wilson trace identities passed.")
