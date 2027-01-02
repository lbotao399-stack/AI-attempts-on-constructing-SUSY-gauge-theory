"""Exact original C length/remote nested boundary and typed reverse seed geometry."""
from itertools import product, combinations
from fractions import Fraction
from collections import defaultdict

def adv(x,i,n):
    y=list(x);y[i]=(y[i]+1)%n;return tuple(y)
def parent(x,L,m):return tuple(((a+(L-1)//2)//L)%m for a in x)
def dist(x,y,m):return max(min((a-b)%m,(b-a)%m) for a,b in zip(x,y))
def qrev(S,Q):return {s for s,P in S.items() if P & Q}
def hit(S,chosen,Q):return any(S[s]&Q for s in chosen)
def frozen(S,chosen,x,y,tree,r,m):return (not tree) and any(any(dist(a,x,m)<=10*r or dist(a,y,m)<=10*r for a in S[s]) for s in chosen)
planes=list(combinations(range(4),2)); count=0
for L,m in [(1,2),(3,2),(3,3)]:
    n=L*m;U=list(product(range(m),repeat=4));N=list(product(range(n),repeat=4))
    S={}
    for x in N:
        for i,j in planes:
            S[('fine',x,i,j)]={parent(y,L,m) for y in (x,adv(x,i,n),adv(x,j,n),adv(adv(x,i,n),j,n))}
    for x in U:
        for i in range(4):S[('noise',x,i)]={x,adv(x,i,m)}
        S[('flag',x)]={x}
    fiber=defaultdict(int)
    for x in N:fiber[parent(x,L,m)]+=1
    assert all(fiber[y]==L**4 for y in U)
    reverse=defaultdict(set)
    for s,P in S.items():
        assert all(dist(x,y,m)<=1 for x in P for y in P)
        for y in P:reverse[y].add(s)
    for y in U:assert len(reverse[y])<=24*L**4+9
    chosen={s for i,s in enumerate(S) if i%37==1}
    # Independent exact full reverse incidence and positive/negative selection agreement.
    for Q in [{y} for y in U]+[{U[0],U[-1]},set(),set(U)]:
        R=qrev(S,Q);assert R==set().union(*(reverse[y] for y in Q))
        assert len(R)<=(24*L**4+9)*len(Q)
        assert hit(S,chosen,Q)==bool(chosen & R)
        chosen2=(chosen & R)|({s for s in S if s not in R and s not in chosen})
        assert hit(S,chosen,Q)==hit(S,chosen2,Q)
        if Q:assert all(min(dist(x,y,m) for y in Q)<=1 for s in R for x in S[s])
        count+=1
# True original closed 600r/10r boundary example, on a large physical torus.
# No actual fitted stage is sampled; exact arithmetic on one real geometric
# label layout tests that old required-only check can falsely pass.
r=500_000;M=2_000_000_000;L=3
# R_d=floor(r/100000)=5; equality eligible, winding length 6 not eligible.
Rd=r//100000
assert Rd==5 and all(k<=Rd for k in (0,5)) and not 6<=Rd
root=(0,0,0,0);Hedge=601*r # lifted rect radius=r, followed by H600 margin
x=(L*Hedge+(L-1)//2,0,0,0);y=adv(x,0,L*M)
px,py=parent(x,L,M),parent(y,L,M)
assert px==(Hedge,0,0,0) and py==(Hedge+1,0,0,0)
seed=(Hedge+1+10*r,0,0,0)
assert dist(seed,root,M)>Hedge and dist(seed,py,M)==10*r
assert dist(seed,root,M)<=621*r
S={('flag',seed):{seed},('flag',(620*r,0,0,0)):{(620*r,0,0,0)}}
# far seed is in classification halo but not complete H600 / nested freeze potential.
assert dist((620*r,0,0,0),root,M)<=621*r
assert not frozen(S,{('flag',(620*r,0,0,0))},px,py,False,r,M)
assert frozen(S,{('flag',seed)},px,py,False,r,M)
assert not frozen(S,{('flag',seed)},px,py,True,r,M)
# actual old required-only near-root query misses the true edge freeze.
assert not frozen(S,{('flag',seed)},root,adv(root,0,M),False,r,M)
# Any frozen link from H600 has other endpoint at most 1 further, so nested
# queries around those endpoints stay within H600+10r+1 exactly; e here attains it.
assert dist(seed,root,M)==Hedge+10*r+1
print(f'PASS: {count} exact possible/selected reverse queries on 3 physical centered lattices; full incident diameter/count; true nested freeze outside H600, closed thresholds, distinct 620r classification halo.')
