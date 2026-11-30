"""Finite exact controls; geometry fixture and scalar algebra, not the physical measure."""
from fractions import Fraction as F
from itertools import product
from math import prod
# Every literal canonical top slot has length 4, row index0 only.
checks=0
for R,i,j,kept,k in product(range(4,11),range(8),range(8),(False,True),range(-2,3)):
    row=lambda n:F(k,7) if n==0 else 0
    ell=lambda n:4
    long=not(ell(i)<=R and ell(j)<=R)
    assert (F(row(i)*row(j),2) if long and kept else 0)==0
    checks+=1
print("literal top pairs",checks)
assert (F(1,7)**2/2)>0 # before R=4 a sole row is not automatically zero
# fundamental SU2 one-face normalized residual
for d in range(1,51):
    for n in range(-d,d+1):
        a=F(n,d);q=2*(1-a)
        s=1-a-(1-a*a)/2-(1-a*a)**2/8
        assert 0<=s<=q**3/16
print("SU2 surplus controls",sum(2*d+1 for d in range(1,51)))
# Log budget shares, one common probability event.
for A,n,m,fee in product(range(1,11),range(9),range(9),range(9)):
    W=F(A*fee,32*8)
    assert -A*(F(n,4)+F(m,16))+W*(n+m)<=-A*(F(n,8)+F(m,32))
print("shared alarm controls",10*9**3)
# Geometric finite partial sums and fixed cutoff.
for d,n in product(range(1,21),range(51)):
    q=F(1,2*d)
    assert sum(q**i for i in range(1,n+1))<=2*q
print("finite geometric controls",20*51)
# One-dimensional torus embedded geometry analogue: typed seed labels
# can coincide spatially, retain multiplicities in shares.
B=2;N=47;L=3
def dist(a,b):return min((a-b)%N,(b-a)%N)
def ball(a,r):return {x for x in range(N) if dist(a,x)<=r}
def skin(seed):return set.union(*(ball(q,6*B) for q in seed[1]))
seeds=[('face-0',{0,1}),('noise-0',{0,1}),('flag-24',{24})]
# Compute connected packet partition by actual overlaps.
pieces=[{i} for i in range(len(seeds))]
while True:
    ps=[set.union(*(skin(seeds[i]) for i in s)) for s in pieces]
    hit=next(((i,j) for i in range(len(ps)) for j in range(i) if ps[i]&ps[j]),None)
    if not hit:break
    i,j=hit;pieces[j]|=pieces.pop(i)
assert sum(map(len,pieces))==len(seeds)
for x in range(N):
    Y=ball(x,2*B)
    witnesses=[i for i,seed in enumerate(seeds) if any(dist(x,y)<=2*B for y in seed[1])]
    if not witnesses:continue
    owners={k for k,p in enumerate(pieces) if p.intersection(witnesses)}
    assert len(owners)==1
    assert all(Y<=skin(seeds[i]) for i in witnesses)
print("typed overlap/seed fixture PASS")
# 4D positive face incidence, with distinct endpoint supports.
from itertools import combinations
N4=5
zero=(0,)*4
def add(x,i,s=1):
    y=list(x);y[i]=(y[i]+s)%N4;return tuple(y)
def verts(x,i,j): return {x,add(x,i),add(x,j),add(add(x,i),j)}
faces=[(x,i,j,verts(x,i,j)) for x in product(range(N4),repeat=4) for i,j in combinations(range(4),2)]
assert sum(zero in v for _,_,_,v in faces)==24
target=verts(zero,0,1)
touch=[(x,i,j) for x,i,j,v in faces if v&target]
assert len(touch)<=96
print("4D incident faces",len(touch),"<=96")
