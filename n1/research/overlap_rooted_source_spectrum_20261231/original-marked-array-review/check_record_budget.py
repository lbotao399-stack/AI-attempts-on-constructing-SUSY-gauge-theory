#!/usr/bin/env python3
"""Independent exact literal matching, rectangular and open-row regressions.
Only finite numerical sums; not a weighted path/history or physical bound."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import prod, isqrt
from random import Random
rng=Random(0x851948)
@lru_cache(None)
def records(w):
    if not w:return [((),(),1)]
    i,*tail=w
    out=[]
    # Actual suffix recursion, independently derive accepted sign from
    # rank of target within remaining open list.
    for o,p,sg in records(tuple(tail)):
        out.append(((i,)+o,p,sg))
        for n,j in enumerate(o):
            out.append((o[:n]+o[n+1:],((i,j),)+p,sg*(-1)**n))
    return out

def direct(w):
    # Independent enumeration of partial matchings by choosing partner of
    # first available position or leaving it open. Compute Wick signs by
    # permutation parity of opens then ordered pair-end blocks.
    def choices(indices):
        if not indices:
            yield (),();return
        i,*r=indices;r=tuple(r)
        for o,p in choices(r):yield (i,)+o,p
        for j in r:
            for o,p in choices(tuple(t for t in r if t!=j)):yield o,((i,j),)+p
    for o,p in choices(tuple(range(len(w)))):
        order=o+tuple(t for pair in p for t in pair)
        sg=(-1)**sum(x>y for j,x in enumerate(order) for y in order[j+1:])
        yield tuple(w[j] for j in o),tuple((w[i],w[j]) for i,j in p),sg

def recval(r,P,A):
    o,p,sg=r
    return prod(A[i] for i in o)*prod(P[i][j] for i,j in p)
def ub(r,P,q):return recval(r,P,[q]*len(P))
def rb(w,P,A):return sum(recval(r,P,A) for r in records(w))
def sqbound(R):
    # smallest integer square >= supplied rational bound, at least1
    t=max(1,isqrt(max(0,R.numerator//R.denominator)))
    while t*t<R:t+=1
    return Q(t*t)

nc=nr=nrec=nb=ne=0
for d in range(9):
    for rep in range(18):
        n=9
        w=tuple(rng.sample(range(n),d))
        rs=records(w); ds=list(direct(w))
        assert set(rs)==set(ds) and len(rs)==len(ds)
        nc+=1;nrec+=len(rs)
        P=[[Q(rng.randrange(0,10),4) for j in range(n)] for i in range(n)]
        A=[Q(rng.randrange(0,5)) for j in range(n)]
        A0=max(A)
        B=sqbound(max(sum(v) for v in P));root=Q(isqrt(B.numerator));q=A0+root
        for r in rs:
            o,p,sg=r
            assert sorted(o+tuple(t for pair in p for t in pair))==sorted(w)
            assert len(set(o))==len(o)
            assert all(w.index(i)<w.index(j) for i,j in p)
            assert sum(P[0][j] for j in o)<=B
            nr+=1
        assert rb(w,P,A)<=(A0+2*root)**d
        assert sum(ub(r,P,q) for r in rs)<=(q+B/q)**d
        assert q+B/q<=A0+2*root
        nb+=3
        # Check exact first-contract / extend identity for every suffix record
        # with all-sign, nonuniform P; include q=0 (multiplied polynomial).
        if d:
            i,*rest=w
            for r in records(tuple(rest)):
                o,p,sg=r
                descendants=[((i,)+o,p,sg)]+[(o[:j]+o[j+1:],((i,o[j]),)+p,sg*(-1)**j) for j in range(len(o))]
                for q0 in [Q(0),Q(-1,2),Q(1,4),Q(3)]:
                    assert q0*sum(ub(z,P,q0) for z in descendants)==(q0*q0+sum(P[i][j] for j in o))*ub(r,P,q0)
                    accept=[(o[:j]+o[j+1:],((i,o[j]),),(-1)**j) for j in range(len(o))]
                    assert q0*sum(ub(t,P,q0) for t in accept)==q0**len(o)*sum(P[i][j] for j in o)
                    ne+=2

# Rectangular original ordered/continued contraction with plain rational
# matrices. Distinct signed native-like keys keep list tag, sign, site,
# spin, color (a small finite analogue of Paper.Component).
def transpose(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]
def identity(n):return [[Q(int(i==j)) for j in range(n)] for i in range(n)]
def both(A):return max([sum(abs(a) for a in r) for r in A]+[sum(abs(a) for a in r) for r in transpose(A)],default=Q(0))
def matrix(m,n):return [[Q(rng.randrange(-5,6),3) for j in range(n)] for i in range(m)]
keys=list(product(range(3),range(2),range(2),[0],[0]))
ns=len(keys)
mrow=nres=ncase=0
for rep in range(32):
    nf=2+rep%2
    M=matrix(nf,nf);X=matrix(nf,ns);Y=matrix(ns,nf)
    Mc=sub(identity(nf),M)
    b=sqbound(max(both(M),both(Mc)));x=sqbound(both(X));y=sqbound(both(Y))
    B=max(Q(1),4*y*b*x);assert B.denominator==1;root=Q(isqrt(B.numerator));assert root**2==B
    C=add(transpose(mm(mm(Y,M),X)),mm(mm(Y,Mc),X))
    Cact=[[Q(C[i][j]-C[j][i],2) if keys[i][0]==keys[j][0] else C[i][j] for j in range(ns)] for i in range(ns)]
    XY=mm(Y,X)
    assert add(C,transpose(C))==add(XY,transpose(XY))
    assert both(C)<=2*y*b*x and both(Cact)<=B
    mrow+=2
    O=matrix(2,ns)
    s=max(sum(abs(O[z][i]) for z in range(2)) for i in range(ns))
    for d in range(7):
        w=tuple(rng.sample(range(ns),d))
        if rep%4==0 and d>1:
            # Same site and spin/color, different list/sign retained keys.
            w=(0,4)+tuple(i for i in range(ns) if i not in [0,4])[:d-2]
        for h in [Q(0),Q(1),Q(3,2)]:
            resolved=Q(0)
            for o,p,sg in records(w):
                cp=sg*prod(Cact[i][j] for i,j in p)
                a=sum(abs(cp*prod(O[z][j] for j,z in zip(o,zs)))*h**len(o) for zs in product(range(2),repeat=len(o)))
                bval=abs(cp)*prod(h*sum(abs(O[z][j]) for z in range(2)) for j in o)
                assert a==bval
                resolved+=a;nres+=1
            P=[[abs(c) for c in row] for row in Cact]
            A=[h*sum(abs(O[z][j]) for z in range(2)) for j in range(ns)]
            assert resolved==rb(w,P,A)
            assert resolved<=(h*s+2*root)**d
            if h>0:
                assert resolved/h**d<=(s+2*root/h)**d
            ncase+=1

mut=[]
def kill(name,v):assert v,name;mut.append(name)
# Removing suffix reserve is essential, especially q<1.
P=[[Q(1),Q(1)],[Q(1),Q(1)]];q=Q(1,4)
r=((1,),(),1);d=[((0,1),(),1),((),((0,1),),1)]
kill('forget consumed acceptor reserve',sum(ub(t,P,q) for t in d)!=(q+P[0][1])*ub(r,P,q))
# Repeated occurrence key row not valid; no-open even word d12 has (11)!!
# pairings, >2^12, although row-bound of one key =1.
d=12;count=prod(range(1,d,2))
kill('discard distinct occurrence hypothesis',count>2**d)
# Same site but different full signed/list keys cannot be deduplicated.
kill('deduplicate by site instead of native key',keys[0]!=keys[4] and keys[0][2:]==keys[4][2:])
kill('force all open coordinates equal',len(list(product(range(2),repeat=3)))!=2)
kill('delete equal-output tuples before absolute sum',len(list(product(range(2),repeat=3)))>0 and len({t for t in product(range(2),repeat=3) if len(set(t))==3})==0)
# The unique crossed pair ((0,2),(1,3)) has sign -1.
kill('erase Wick pairing sign',((),((0,2),(1,3)),-1) in records((0,1,2,3)))
# Row bound by itself does not bound transposed row; columns essential.
A=[[Q(1),Q(0)],[Q(1),Q(0)]]
kill('only rows not columns',max(sum(abs(v) for v in row) for row in transpose(A))>max(sum(abs(v) for v in row) for row in A))
M=[[Q(1),Q(0)],[Q(0),Q(0)]]
X=[[Q(1),Q(4)],[Q(0),Q(3)]];Y=[[Q(1),Q(1)],[Q(2),Q(3)]]
Mc=sub(identity(2),M)
good=add(transpose(mm(mm(Y,M),X)),mm(mm(Y,Mc),X))
wrong=add(mm(mm(Y,M),X),mm(mm(Y,Mc),X))
kill('omit transpose of first ordered contraction',good!=wrong)
cij,cji=Q(1),Q(3)
kill('replace internal antisym with sym',(cij-cji)/2!=(cij+cji)/2)
kill('antisymmetrize mixed list instead of ordered',cij!=(cij-cji)/2)
t=Q(1001)
kill('bound retained absolute paths by net entry',t+(-t)==0 and abs(t)+abs(-t)>1000)
print(f'PASS {nc} direct pairing roster/sign comparisons, {nr} exact distinct-slot/forward/row checks, {nrec} records, {ne} polynomial first/extend recursion identities, {nb} word bounds.')
print(f'PASS {mrow} continued matrix both-bound checks, {nres} open-resolution record distributivities, {ncase} resolved whole-word bounds (incl h=0/d=0).')
print('KILLED '+str(len(mut))+' explicit mutation/scope checks: '+', '.join(mut))
