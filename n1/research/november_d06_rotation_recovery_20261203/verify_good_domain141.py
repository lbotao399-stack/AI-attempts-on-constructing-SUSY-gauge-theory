"""Finite exact replay for R141's new actual constrained-domain reduction.
Cochain rank/flux and finite graph Euler fixtures are algebraic checks, not
finite-volume physical measurements or formal proofs of the diffusion theorem.
"""
from pathlib import Path
from hashlib import sha1
from itertools import product, combinations
from fractions import Fraction as F
from math import prod

here=Path(__file__).resolve().parent
scope=Path("n1/research/november_d06_rotation_recovery_20261203")
root=here.parents[2] if here.name==scope.name else here.parent/"r141_leads/replay_repo"
pins={
 "local_center_decoder_candidate.md":"fee7d7d66e272429b4f7a2557150679673f9e5ca",
 "local_center_decoder_six_addendum.md":"53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff",
 "local_center_decoder_six_review.md":"e102bada4dee5e016d8f5d53238461de33282925",
 "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
 "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
 "hodge139.md":"7951a9720f66e1c92a2437038609ba90fe35262b",
 "quotient_clock140.md":"bf0508cd7d4ee77ab4ee84146f989119e38eb318",
 "hodge140.md":"14ef665f9fa9043de0063f0fdf6adea6184abf99",
 "next140.md":"08320f849442751b0432044cab227ee85a2fc03c"
}
for n,h in pins.items():
    b=(root/scope/n).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h,n

def rank2(rows):
    basis={}
    for r in rows:
        while r:
            p=r.bit_length()-1
            if p in basis: r^=basis[p]
            else:
                basis[p]=r
                break
    return len(basis)
def xor_all(xs):
    a=0
    for x in xs: a^=x
    return a
def rows_selected(r, rows):
    while r:
        i=(r&-r).bit_length()-1
        yield rows[i]
        r^=1<<i

# Physical periodic cubical cochain incidence; exact rank/flux, not a
# weak-field assumption. Sizes 2,3,4 are finite geometry checks only.
cochains=[]
for N in (2,3,4):
    vs=list(product(range(N),repeat=4))
    idx={x:i for i,x in enumerate(vs)}
    pairs=list(combinations(range(4),2))
    pidx={p:i for i,p in enumerate(pairs)}
    def nxt(x,i): return tuple((v+(j==i))%N for j,v in enumerate(x))
    def e(x,i): return 1<<(4*idx[x]+i)
    def p(x,i,j): return 1<<(6*idx[x]+pidx[tuple(sorted((i,j)))])
    d1=[e(x,i)^e(nxt(x,i),j)^e(nxt(x,j),i)^e(x,j)
        for x in vs for i,j in pairs]
    d2=[p(x,i,j)^p(nxt(x,k),i,j)^p(x,i,k)^p(nxt(x,j),i,k)^p(x,j,k)^p(nxt(x,i),j,k)
        for x in vs for i,j,k in combinations(range(4),3)]
    flux=[]
    for i,j in pairs:
        flux.append(xor_all(p(x,i,j) for x in vs if all(x[k]==0 for k in range(4) if k not in (i,j))))
    assert all(xor_all(rows_selected(r,d1))==0 for r in d2+flux)
    v=N**4
    assert rank2(d1)==3*v-3
    assert rank2(d2)==3*v-3
    assert rank2(d2+flux)==rank2(d2)+6
    assert 6*v-rank2(d2+flux)==rank2(d1)
    assert 4*v-rank2(d1)==v+3
    counts=[0]*(4*v)
    for r in d1:
        for i in range(4*v):
            if (r>>i)&1: counts[i]+=1
    assert set(counts)=={6}
    cochains.append((N,rank2(d1),rank2(d2),rank2(d2+flux)))

# Good-lift finite conditional multiplicity: exact equality with restricted
# decoded weights; bad lifts can coexist over good Y, not nu|A.
weights=[[3,3,2,1],[0,0,5,7],[4,4,1,1]]
good=[[1,1,0,0],[0,0,0,0],[1,1,0,0]]
Z=sum(map(sum,weights))
r=1-F(sum(sum(w*g for w,g in zip(row,mask)) for row,mask in zip(weights,good)),Z)
Zg=sum(sum(w*g for w,g in zip(row,mask)) for row,mask in zip(weights,good))
gamma=[F(sum(w*g for w,g in zip(row,mask)),Zg) for row,mask in zip(weights,good)]
assert gamma==[F(3,7),0,F(4,7)]
nu=[F(sum(w),Z) for w in weights]
nuA=[nu[0]/(nu[0]+nu[2]),0,nu[2]/(nu[0]+nu[2])]
# This fixture has unequal relative bad-mass ratios on A.
assert nuA!=gamma
assert sum(abs(x-y) for x,y in zip(gamma,nu))/2<=r

def inv(A):
    n=len(A)
    w=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        i=next(i for i in range(j,n) if w[i][j])
        w[i],w[j]=w[j],w[i]
        v=w[j][j]; w[j]=[x/v for x in w[j]]
        for i in range(n):
            if i!=j:
                v=w[i][j]; w[i]=[x-v*y for x,y in zip(w[i],w[j])]
    return [row[n:] for row in w]
def matmul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def mulv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def dotm(f,A,g,w): return sum(a*b*c for a,b,c in zip(f,mulv(A,g),w))

# A full symmetric-conductance continuous-time graph, restricted to a
# proper subset. Compare reflecting vs killed rational Euler semigroups.
graph_checks=0
for m in (3,4,5):
  for seed in range(1,5):
    mass=[F(i+seed) for i in range(m)]
    conduct=[[F(1+(i+j+seed)%3) if i!=j and (i+j+seed)%4 else F(0) for j in range(m)] for i in range(m)]
    goodset=list(range(m-1))
    norm=sum(mass[i] for i in goodset)
    w=[mass[i]/norm for i in goodset]
    n=len(w)
    H=[[sum(conduct[i])/mass[i] if i==j else -conduct[i][j]/mass[i] for j in goodset] for i in goodset]
    J=[[sum(conduct[i][k] for k in goodset)/mass[i] if i==j else H[i][j] for j in goodset] for i in goodset]
    for h in (F(1,10),F(1,2),F(2)):
        D=inv([[F(i==j)+h*H[i][j] for j in range(n)] for i in range(n)])
        R=inv([[F(i==j)+h*J[i][j] for j in range(n)] for i in range(n)])
        d,rp=D,R
        for step in range(1,6):
            assert all(0<=d[i][j]<=rp[i][j] for i in range(n) for j in range(n))
            assert all(sum(row)==1 for row in rp)
            assert all(sum(row)<=1 for row in d)
            assert all(w[i]*rp[i][j]==w[j]*rp[j][i] for i in range(n) for j in range(n))
            B=[[rp[i][j]-d[i][j] for j in range(n)] for i in range(n)]
            loss=dotm([1]*n,B,[1]*n,w)
            for f in product((-1,0,1),repeat=n):
                g=tuple(reversed(f))
                assert abs(dotm(f,B,g,w))<=loss
                graph_checks+=1
            d=matmul(d,D); rp=matmul(rp,R)

# All calendar prices and conditional normalization inequalities, no
# pretending the actual error is numerically measured.
prices=0
for N in (16,36,100,144,400):
  V=N**4
  b=F(V*(1+N*N),N**24)
  for a in (F(1,N),F(1,int(N**0.5))):
    assert a**-6*b<=2*F(1,N**12)
    assert a**-2*V*b<=2*F(1,N**12)
    for r in (F(0),b/2,b):
        assert 1-(1-b)/(1-r)==(b-r)/(1-r)
        assert 0<=(b-r)/(1-r)<=2*b
        prices+=1
    for rad in (1,F(1,2)/a,1/a):
        assert a*a*rad**8*b<=a**-6*b
        prices+=1

print(f"{len(pins)} immutable inputs; cochain exact ranks N,d1,d2,d2+flux={cochains}; "
      f"6 faces per stored link; normalized good-fiber fixture; {graph_checks} signed reflecting/killed Euler checks; "
      f"{prices} physical/conditional/guard prices.")
