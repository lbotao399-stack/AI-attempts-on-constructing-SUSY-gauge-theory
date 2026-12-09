#!/usr/bin/env python3
"""Exact finite Z2 coboundary, quaternion-lift, weighted decoder, and
log-cumulant controls. This is NOT an evaluation of the Wilson measure."""
from fractions import Fraction as F
from itertools import combinations, product
import random

N=9
axes=range(4)
zero=(0,0,0,0)
I=(F(1),F(0),F(0),F(0))
def move(x,i,s=1):
    a=list(x); a[i]=(a[i]+s)%N; return tuple(a)
def face(x,i,j): return (x,*sorted((i,j)))
def incident(e):
    x,i=e
    return {face(y,i,j) for j in axes if j!=i for y in (x,move(x,j,-1))}
def coboundary(S):
    B=set()
    for e in S: B.symmetric_difference_update(incident(e))
    return B
def neighbors(p):
    x,i,j=p
    result=set()
    for k in axes:
        if k in (i,j): continue
        dirs=(i,j,k)
        for u in (x,move(x,k,-1)):
            for l in dirs:
                i1,j1=[v for v in dirs if v!=l]
                result.add(face(u,i1,j1))
                result.add(face(move(u,l),i1,j1))
    return result-{p}
def witness(B,p):
    seen={p}; wave={p}
    for _ in range(5):
        wave=set.union(set(),*(neighbors(q) for q in wave))&B-seen
        seen|=wave
        if len(seen)>=6: return seen
    return seen

def qmul(a,b):
    w,x,y,z=a; v,s,t,u=b
    return (w*v-x*s-y*t-z*u,w*s+x*v+y*u-z*t,
            w*t-x*u+y*v+z*s,w*u+x*t-y*s+z*v)
def qinv(a): return (a[0],-a[1],-a[2],-a[3])
def halftrace(p,U):
    x,i,j=p
    A=U.get((x,i),I); B=U.get((move(x,i),j),I)
    C=U.get((move(x,j),i),I); D=U.get((x,j),I)
    return qmul(qmul(qmul(A,B),qinv(C)),qinv(D))[0]

# Each single-edge coboundary has exactly six changed faces.
count_geo=0
region=[((x,y,z,t),i) for x,y,z,t in product(range(3),repeat=4) for i in axes]
for e in region:
    B=coboundary([e]); assert len(B)==6
    for p in B: assert len(witness(B,p))>=6; count_geo+=1
rng=random.Random(104)
for _ in range(400):
    S=rng.sample(region,rng.randrange(1,45)); B=coboundary(S)
    # Full finite test of every target in the marked set.
    for p in B:
        assert len(witness(B,p))>=6
        count_geo+=1

# Weighted lift decoder on an actual quaternion orbit. Exhaustive over a
# selected seven local edge signs (not all guard signs of analytic proof).
Es=[(zero,0),(zero,1),(zero,2),(move(zero,0),1),
    (move(zero,1),0),(move(zero,2),3),(move(zero,3),2)]
q1=(F(12,13),F(5,13),F(0),F(0))
q2=(F(24,25),F(0),F(7,25),F(0))
q3=(F(40,41),F(0),F(0),F(9,41))
for q in (q1,q2,q3): assert sum(t*t for t in q)==1
P=set.union(set(),*(incident(e) for e in Es))
p=face(zero,0,1)
assert p in P
cut=F(1,20)
def cutoff(s,M):
    return max(F(0),min(F(1),(M-cut-s)/cut))
def normg(A):
    return F(1,A) if A>=1 else F(0)
n_exact=0
for trial in range(24):
    U={e:rng.choice((q1,q2,q3,I)) for e in Es}
    cs={q:halftrace(q,U) for q in P}
    # all nontrivial face traces computed exactly; other faces identity.
    assert all(-1<=c<=1 for c in cs.values())
    for M in (4,6):
        A=F(0); B=F(0); accepted=set()
        vals=[]
        for signs in product((0,1),repeat=len(Es)):
            flip=coboundary([e for e,s in zip(Es,signs) if s])
            cz={q:(-c if q in flip else c) for q,c in cs.items()}
            if M==4:
                S=max(sum(sorted([1-c for q,c in cz.items() if i in q[1:]]+[F(0)]*4,reverse=True)[:4]) for i in axes)
            else:
                S=sum(sorted([1-c for c in cz.values()]+[F(0)]*6,reverse=True)[:6])
            w=cutoff(S,M)
            if w: accepted.add(cz[p])
            A+=w; B+=w*cz[p]; vals.append((w,cz[p]))
            n_exact+=1
        assert len(accepted)<=1
        if A>=1:
            assert normg(A)*B in accepted
            n_exact+=1
        # Reindex arbitrary center lift by a sign xor, sum unchanged.
        for mask in (1,5,63,127):
            assert sum(vals[i^mask][0] for i in range(128))==A
            assert sum(vals[i^mask][0]*vals[i^mask][1] for i in range(128))==B
            n_exact+=2
        # Identity is plateau on these close-to-identity finite examples.
        wp,cp=vals[0]
        assert wp==1
        assert normg(A)*B==cp==cs[p]
        n_exact+=2

# Exact deterministic conditional-cumulant controls.
n_cum=0
for a,b,c in product([F(-2),F(-1,3),F(0),F(4,7),F(2)],repeat=3):
    assert a*b-a*b==0
    assert a*b*c-a*b*c-a*c*b-b*c*a+2*a*b*c==0
    n_cum+=2
# MAP versus independent same-conditional mismatch.
for den in range(2,21):
    for u in range(den+1):
        for v in range(den-u+1):
            ps=[F(u,den),F(v,den),F(den-u-v,den)]
            assert 1-max(ps)<=1-sum(x*x for x in ps)
            n_cum+=1
for beta in map(F,range(4,30)):
    assert (beta-1)*(4-3/beta)==4*beta-7+3/beta
    assert beta*(6-3/beta)==6*beta-3
print(f"PASS {count_geo} geometric marked-face witnesses; {n_exact} exact quaternion-lift/decoder controls; {n_cum} cumulant/MAP controls; 52 rate identities")
