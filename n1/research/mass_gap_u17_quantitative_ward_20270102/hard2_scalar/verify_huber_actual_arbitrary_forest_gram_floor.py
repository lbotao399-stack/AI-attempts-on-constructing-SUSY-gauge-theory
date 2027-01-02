# Exact path orientation and counting diagnostics on a 4d odd-block finite torus;
# toy connector mixtures only (the native predictor identity is proved analytically).
from itertools import product
from fractions import Fraction as F
import random
rng=random.Random(20270102)
L=3; M=3; N=L*M; dim=4
fine=list(product(range(N),repeat=dim)); coarse=list(product(range(M),repeat=dim))
def step(x,j,s,n=N):return tuple((a+s*(i==j))%n for i,a in enumerate(x))
def parent(x):return tuple(((a+1)%N)//L for a in x)
def root(y):return tuple(L*a for a in y)
T={}
for y in coarse:
    rr=root(y); known={rr:[]}; queue=[rr]
    while queue:
        x=queue.pop(0)
        dirs=list(product(range(dim),[-1,1]));rng.shuffle(dirs)
        for j,s in dirs:
            z=step(x,j,s)
            if parent(z)!=y or z in known:continue
            known[z]=known[x]+[(j,s)];queue.append(z)
            T[(x if s==1 else z,j)]=True
    assert len(known)==L**dim
    for x,path in known.items():T[x]=path
def walk(x,path,A):
    val=0
    for j,s in path:
        z=step(x,j,s)
        val+=s*A[(x if s==1 else z,j)]
        x=z
    return x,val
def rev(p):return [(j,-s) for j,s in reversed(p)]
phi={x:rng.randrange(-10,11) for x in fine}
dphi={(x,j):phi[step(x,j,1)]-phi[x] for x in fine for j in range(dim)}
A={(x,j):0 if (x,j) in T else rng.randrange(-3,4) for x in fine for j in range(dim)}
cross={}
for x in fine:
    y=parent(x)
    for j in range(dim):
        z=step(x,j,1); y2=parent(z)
        p=T[x]+[(j,1)]+rev(T[z])
        end,v=walk(root(y),p,A)
        assert end==root(y2) and v==A[(x,j)]
        e,gv=walk(root(y),p,dphi)
        assert gv==phi[e]-phi[root(y)]
        if y!=y2:
            assert y2==step(y,j,1,M)
            cross[y,j]=cross.get((y,j),0)+1
assert len(cross)==M**dim*dim and all(c==L**3 for c in cross.values())
# Three genuine root-to-root sample routes including transverse detours.
for y in coarse:
    for j in range(dim):
        k=(j+1)%dim; rr=root(y)
        ps=[[(j,1)]*L,[(k,1)]+[(j,1)]*L+[(k,-1)],[(k,-1)]+[(j,1)]*L+[(k,1)]]
        rs=[walk(rr,p,dphi) for p in ps]
        assert all(e==root(step(y,j,1,M)) for e,v in rs)
        assert sum(F(v,3) for e,v in rs)==phi[rs[0][0]]-phi[rr]
print('PASS arbitrary rooted forest path/crossing and pure-gradient connector tests on 4d 3^4 cells, L=3')
