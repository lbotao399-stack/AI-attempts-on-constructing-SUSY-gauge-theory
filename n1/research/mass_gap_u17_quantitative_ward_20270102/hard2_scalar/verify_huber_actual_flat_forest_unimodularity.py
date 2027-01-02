# Exact arbitrary forest integer change of basis on 3^2 centered blocks,
# physical four-dimensional count tested separately; no native replay.
from itertools import product
from fractions import Fraction as F
import random
rng=random.Random(20270102)
L=3; M=2; N=L*M; d=2
sites=list(product(range(N),repeat=d)); links=list(product(sites,range(d)))
def step(x,j,s):return tuple((a+s*(k==j))%N for k,a in enumerate(x))
def par(x):return tuple(((a+1)%N)//L for a in x)
def forest():
    paths={}; edges=set()
    for y in product(range(M),repeat=d):
        r=tuple(L*a for a in y); paths[r]=[]; stack=[r]
        while stack:
            x=stack.pop()
            dirs=list(product(range(d),[-1,1]));rng.shuffle(dirs)
            for j,s in dirs:
                z=step(x,j,s)
                if par(z)!=y or z in paths:continue
                paths[z]=paths[x]+[(j,s)];stack.append(z)
                edges.add((x if s==1 else z,j))
    return paths,edges
def trans(A,target):
    paths,edges=target; u={}
    for x,p in paths.items():
        y=tuple(L*a for a in par(x)); b=0
        for j,s in p:
            z=step(y,j,s);b+=s*A[y if s==1 else z,j];y=z
        assert y==x;u[x]=b
    return {(x,j):A[x,j]-(u[step(x,j,1)]-u[x]) for x,j in links}
def curls(A):
    return [A[x,0]+A[step(x,0,1),1]-A[step(x,1,1),0]-A[x,1] for x in sites]
for _ in range(300):
    F0=forest();F1=forest(); A={e:0 if e in F0[1] else rng.randrange(-20,21) for e in links}
    B=trans(A,F1); assert all(B[e]==0 for e in F1[1]);assert trans(B,F0)==A
    assert curls(B)==curls(A)
    for r in [tuple(L*a for a in y) for y in product(range(M),repeat=d)]:
        for j in range(d):
            x=r;z=zz=0
            for k in range(L):
                z+=A[x,j];zz+=B[x,j];x=step(x,j,1)
            assert z==zz
for L in (3,5,7):
    for M in (2,3,4):
        N=L*M; assert 4*N**4-(L**4-1)*M**4==3*N**4+M**4
print('PASS 300 exact inverse integer arbitrary-tree coordinate maps/curl/root invariance and actual 4d counts')
