"""Independent exact R123 twisted wall guard, sewing, closure, and sector calibration fixtures."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce
from operator import xor
from math import prod

# Time axis zero. A fundamental center sign field translates temporal sheets.
N=8
def sh(x,d,s=1,n=N):
    return tuple((v+s)%n if i==d else v for i,v in enumerate(x))
cuts=(1,5)
geom=0
for eta in range(8):
    def seam(x,u):
        return (u>0 and bool(eta & (1<<(u-1))) and x[u]==N-1)
    def field(x,u):
        return bool(cuts[0]<x[0]<=cuts[1] and seam(x,u))
    for x in product(range(N),repeat=4):
        for u,v in combinations(range(4),2):
            ds=(field(x,u)^field(sh(x,u),v)^field(sh(x,v),u)^field(x,v))
            assert ds == (u==0 and x[0] in cuts and seam(x,v))
            geom+=1

# A consists of the central face and the other five in each of its four incident cubes.
# Check the reflected support, including inverse temporal orientation, not just orientation counts.
N=64
def move(x,d,k=1):
    z=list(x);z[d]+=k;return tuple(z)
def star(x,u,v):
    faces={(x,u,v)}
    for w in set(range(4))-{u,v}:
        for s in (0,-1):
            floor=move(x,w,s)
            for a,b in combinations(sorted([u,v,w]),2):
                c=({u,v,w}-{a,b}).pop()
                faces.add((floor,a,b));faces.add((move(floor,c),a,b))
    return faces
def verts(F):
    return {p for x,u,v in F for p in (x,move(x,u),move(x,v),move(move(x,u),v))}
ref=0
for t in (-1,0,1,16,62,63,64):
    for u,v in combinations(range(4),2):
        A=star((t,0,-1,63),u,v)
        V=verts(A)
        assert len(A)==21
        lo=min(p[0] for p in V); hi=max(p[0] for p in V)
        c=lo-1
        def R(x):return (2*c+1-x[0],*x[1:])
        RA={(move(R(x),0,-(int(u==0)+int(v==0))),u,v) for x,u,v in A}
        assert len(RA)==21 and V.isdisjoint(verts(RA))
        combined=A|RA
        folded={(tuple(xi%N for xi in x),u,v) for x,u,v in combined}
        assert len(combined)==len(folded)==42 and hi-lo<4
        vv=verts(combined)
        assert max(x[0] for x in vv)-min(x[0] for x in vv) < 8
        assert all(x[0]%N not in (c%N,(c+N//2)%N) for x,u,v in A if u==0)
        ref+=1
assert F(15,16)*F(7323,4000)==F(109845,64000)
assert 4*F(109845,64000)-4>2

# Raw wall lifts vs difference bridge on eight sectors and nonconstant root-weighted fields.
def chi(e,g):return (-1)**((e&g).bit_count()%2)
tot=0
for seed in range(1,9):
    R=3
    sectors=[]; free=[]; D=[]
    for a in range(4):
        rows=[[1+((seed+3*a+2*i+j*j+3*i*j)%11) for j in range(8)] for i in range(R)]
        sumr=prod(sum(row) for row in rows)
        z=[0]*8
        for v in product(range(8),repeat=R):
            k=reduce(xor,v,0);z[k]+=prod(rows[i][v[i]] for i in range(R))
        # One distinguished initial g and eta-shifted terminal g, not a free-volume factor.
        for eta in range(8):
            seq=0
            for g in product(range(8),repeat=R):
                seq+=prod(rows[i][g[i]^(g[(i+1)%R]^(eta if i==R-1 else 0))] for i in range(R))
            assert seq==8*z[eta]
        local=seed+a+1
        sectors.append([local*r for r in z])
        free.append(local*sumr)
        D.append([F(8*r,sumr) for r in z])
    Z=[sum(tab[g] for tab in sectors) for g in range(8)]
    A=sum(Z)
    assert A==sum(free)
    mu=[F(x[0],Z[0]) for x in sectors]
    nu=[F(w,A) for w in free]
    assert sum(mu[i]/D[i][0] for i in range(4))==F(A,8*Z[0])
    assert all(mu[i]==nu[i]*D[i][0]*F(A,8*Z[0]) for i in range(4))
    mark=[F(2*i-seed,i+1) for i in range(4)]
    assert sum(mu[i]*mark[i]/D[i][0] for i in range(4))==F(A,8*Z[0])*sum(w*m for w,m in zip(nu,mark))
    flux=[F(sum(chi(e,g)*Z[g] for g in range(8)),8*Z[0]) for e in range(8)]
    assert flux[0]==F(A,8*Z[0]) and sum(flux)==1
    # Other fluxes in these arbitrary finite fixtures need not all be positive.
    for e in range(8):
        assert flux[0]-flux[e]==F(sum(Z[g] for g in range(8) if chi(e,g)<0),4*Z[0])
    tot+=1
# One inverse moment does not bound two: normalized posterior reweighting exactly as above.
for k in range(2,18):
    nu=(F(1,2),F(1,2));D=(F(1,k),2-F(1,k))
    mu=[u*d for u,d in zip(nu,D)]
    assert sum(mu)==1 and sum(u/d for u,d in zip(mu,D))==1
    assert sum(u/d**2 for u,d in zip(mu,D))>=F(k,2)
print(f"OK: {geom} center-coboundary sheet faces, {ref} wrapped/reflected 21+21-face witnesses, {tot} independent finite root-weighted eight-sector mixtures, 16 reciprocal countercontrols.")
