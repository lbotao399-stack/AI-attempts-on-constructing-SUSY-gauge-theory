"""Exact rational convention/flow fixture for local projector index transgression.
Only tests finite algebra/sign and chosen graph routing, not physical overlap locality.
"""
from fractions import Fraction as F
from random import Random
from itertools import product

def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def transpose(a): return [list(row) for row in zip(*a)]
def mul(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sub(a,b): return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def mm(o,rng,steps):
    for _ in range(steps):
        i,j=rng.sample(range(len(o)),2)
        u=F(rng.randint(1,5),rng.randint(2,7)); c=(1-u*u)/(1+u*u);s=2*u/(1+u*u)
        oldi,oldj=o[i][:],o[j][:]
        o[i]=[c*a-s*b for a,b in zip(oldi,oldj)]
        o[j]=[s*a+c*b for a,b in zip(oldi,oldj)]
    return o
def diag(v):return [[v[i] if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def block(a,b):return [list(r)+[F(0)]*len(b) for r in a]+[[F(0)]*len(a)+list(r) for r in b]
def tr_block(a,inds):return sum(a[i][i] for i in inds)
def case(ncells,seed):
    rng=Random(seed)
    # Toy local dimensions: fine positive/negative each 2, coarse positive/negative each 1.
    nf,nc=4*ncells,2*ncells
    OF=mm(eye(nf),rng,16);OH=mm(eye(nc),rng,12)
    # Equal total relative index but different distribution; rank P=2n+1, rank H=n+1.
    pkeep=list(range(2*ncells+1));hkeep=list(range(ncells+1))
    p=mul(mul(OF,diag([F(i in pkeep) for i in range(nf)])),transpose(OF))
    h=mul(mul(OH,diag([F(i in hkeep) for i in range(nc)])),transpose(OH))
    q=block(p,sub(eye(nc),h)); Qbasis=block(OF,OH)
    keep=pkeep+[nf+i for i in range(nc) if i not in hkeep]
    m=len(keep); assert m==3*ncells
    U0=[transpose(Qbasis)[i] for i in keep]
    U=mul(mm(eye(m),rng,12),U0)
    assert mul(U,transpose(U))==eye(m) and mul(transpose(U),U)==q
    # Non-isometric R=diag(d) U, Z=RQR^T; exact diagonal normalization.
    d=[F(i+2,i+1) for i in range(m)]
    R=mul(diag(d),U); Z=mul(mul(R,q),transpose(R))
    assert Z==diag([z*z for z in d])
    assert mul(mul(diag([1/z for z in d]),R),q)==U
    src=[list(range(4*x,4*x+4))+list(range(nf+2*x,nf+2*x+2)) for x in range(ncells)]
    dst=[list(range(3*y,3*y+3)) for y in range(ncells)]
    w=[[sum(U[i][j]**2 for i in dst[y] for j in src[x]) for x in range(ncells)] for y in range(ncells)]
    # Donor positive spectral projection convention q_f=half-dim−Tr P.
    nu=[F(2)-tr_block(p,list(range(4*x,4*x+4)))-(F(1)-tr_block(h,list(range(2*x,2*x+2)))) for x in range(ncells)]
    assert all(nu[x]==sum(w[x])-sum(w[y][x] for y in range(ncells)) for x in range(ncells))
    assert sum(nu)==0 and any(nu)
    # Route nonnegative x->y flow along shortest cyclic edges; positive edge j goes j->j+1.
    flow=[F(0)]*ncells
    for x,y in product(range(ncells),repeat=2):
        forward=(y-x)%ncells; backward=(x-y)%ncells
        if forward<=backward:
            for i in range(forward):flow[(x+i)%ncells]+=w[y][x]
        else:
            for i in range(backward):flow[(x-i-1)%ncells]-=w[y][x]
    assert all(nu[x]==flow[(x-1)%ncells]-flow[x] for x in range(ncells))
    f=[F(rng.randint(-5,7),rng.randint(1,4)) for _ in range(ncells)]
    assert sum(a*b for a,b in zip(f,nu))==sum((f[(x+1)%ncells]-f[x])*flow[x] for x in range(ncells))
    # Reversed divergence sign must fail a nonzero fixture.
    assert any(nu[x]!=flow[x]-flow[(x-1)%ncells] for x in range(ncells))
    return 1

if __name__=="__main__":
    total=sum(case(n,seed) for n in (2,3,4) for seed in range(7))
    print("PASS",total,"exact rational projector flow fixtures; reversed donor sign rejected")

