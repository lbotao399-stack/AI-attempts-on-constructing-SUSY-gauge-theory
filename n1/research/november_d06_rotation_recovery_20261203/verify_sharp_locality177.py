#!/usr/bin/env python3
"""Exact Jackson, trace-shift, and actual ordered Wilson closed-walk fixtures."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from random import Random
import sympy as s

counts=Counter()
def chk(label, val):
    assert val, label
    counts[label]+=1

for m in range(1,37):
    tent={j:m-abs(j) for j in range(1-m,m)}
    d=Counter()
    for j,a in tent.items():
        for k,b in tent.items():
            d[j+k]+=a*b
    chk('exact Jackson mass', 3*d[0]==2*m**3+m)
    chk('exact Jackson mass', max(d)==2*m-2)
    for k,value in d.items():
        chk('exact Jackson symmetry', value==d[-k])
    for r in range(-6,7):
        x=Q(r,6)
        old,new=Q(1),x
        c=[old,new]
        for k in range(2,2*m):
            old,new=new,2*x*new-old
            c.append(new)
        left=d[0]+2*sum(d[k]*c[k] for k in range(1,2*m-1))
        right=(tent[0]+2*sum(tent[k]*c[k] for k in range(1,m)))**2
        chk('exact Jackson square', left==right and left>=0)

rng=Random(610177)
for t in range(180):
    n=3+(t%23)
    base=[rng.randrange(-6,9) for _ in range(n)]
    other=base.copy()
    for j in range(1+(t%min(n,5))):
        other[(3*j+t)%n]=rng.randrange(-6,9)
    a,b=sorted(base),sorted(other)
    xs=range(-8,12)
    F=[Q(rng.randrange(-13,14),1+rng.randrange(5)) for _ in xs]
    c=[bisect_right(a,x)-bisect_right(b,x) for x in xs]
    delta=sum(F[x+8] for x in a)-sum(F[x+8] for x in b)
    summation=-sum(c[i]*(F[i+1]-F[i]) for i in range(len(c)-1))
    variation=sum(abs(F[i+1]-F[i]) for i in range(len(c)-1))
    chk('exact finite trace Abel',delta==summation)
    chk('exact finite trace Abel',abs(delta)<=max(map(abs,c))*variation)
    chk('exact finite trace Abel',max(map(abs,c))<=sum(x!=y for x,y in zip(base,other)))

for t in range(120):
    d=4+t%8
    a=[Q(1+rng.randrange(8)) for _ in range(d)]
    a=[x/sum(a) for x in a]
    q=[Q(1+rng.randrange(7)) for _ in a]
    z=sum(x*y for x,y in zip(a,q))
    r=[y/z for y in q]
    b=[x*y for x,y in zip(a,r)]
    A=[Q(rng.randrange(-7,11)) for _ in a]
    B=[Q(rng.randrange(-9,11)) for _ in a]
    dot=lambda p,x:sum(u*v for u,v in zip(p,x))
    A0=[x-dot(a,A) for x in A]
    B0=[y-dot(a,B) for y in B]
    dif=dot(b,[x*y for x,y in zip(A0,B0)])-dot(b,A0)*dot(b,B0)-dot(a,[x*y for x,y in zip(A0,B0)])
    D=max(abs(x-1) for x in r)
    chk('exact normalized covariance', dif*dif<=(D+D*D)**2*dot(a,[x*x for x in A0])*dot(a,[y*y for y in B0]))

for trial in range(96):
    inn, out=3+trial%5, 4+trial%7
    pref=[Q(1+rng.randrange(7)) for _ in range(inn)]
    pref=[a/sum(pref) for a in pref]
    outer=[Q(1+rng.randrange(11)) for _ in range(out)]
    outer=[a/sum(outer) for a in outer]
    fiber=[]
    for _ in outer:
        row=[a*(1+rng.randrange(4)) for a in pref]
        fiber.append([a/sum(row) for a in row])
    ratios=[row[i]/pref[i] for row in fiber for i in range(inn)]
    cap=max(max(ratios),1/min(ratios))
    old=[sum(outer[j]*fiber[j][i] for j in range(out)) for i in range(inn)]
    for j,i in product(range(out),range(inn)):
        chk('exact held-collar product ratio',cap**-2<=fiber[j][i]/old[i]<=cap**2)
    chi_sq=sum(outer[j]*old[i]*(fiber[j][i]/old[i]-1)**2
               for j,i in product(range(out),range(inn)))
    chk('exact held-collar squared density', chi_sq<=(cap**2-1)**2)
    # The exact eigenvalue shell length on a real radius interval.
    ell=Q(1+trial%3,10); rr=ell+Q(3,100)
    delta=Q(1+trial%11,1000)
    radii=[Q(1+rng.randrange(51),100) for _ in range(inn)]
    measure=sum(old[i]*max(Q(0),min(rr,value+delta)-max(ell,value-delta))
                for i,value in enumerate(radii))
    chk('exact cutoff shell width',measure<=2*delta)

# Trace H^k(U)-Tr H^k(U') by one exact edited hopping stencil.
# The other 4D degrees of freedom, both Wilson projectors and charge-compatible
# gamma5 are present in these finite ordered coefficient checks.
nr=(5,7,7,7)
start=(0,0,0,0)
I=s.I
z=s.zeros(2)
id2=s.eye(2)
p=(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1))
G=[z.row_join(-I*f).col_join((I*f).row_join(z)) for f in p]
G.append(z.row_join(id2).col_join(id2.row_join(z)))
g5=G[0]*G[1]*G[2]*G[3]
unit=s.eye(4)
hop={j:-(g5*(unit-(1 if j>0 else -1)*G[abs(j)-1]))/2
     for j in list(range(-4,0))+list(range(1,5))}
hop[0]=Q(17,4)*g5
dirs=tuple(range(-4,5))
quats=[(Q(1),Q(0),Q(0),Q(0)),(Q(3,5),Q(4,5),Q(0),Q(0)),
       (Q(5,13),Q(0),Q(12,13),Q(0)),(Q(15,17),Q(0),Q(0),Q(8,17))]
def mul(q,r):
    a,b,c,d=q; e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):return(q[0],-q[1],-q[2],-q[3])
quats += [mul(quats[1],quats[2]),mul(quats[2],quats[3]),mul(quats[3],quats[1])]
assert mul(quats[1],quats[2])!=mul(quats[2],quats[1])
def step(x,j):
    if j==0:return x
    d=abs(j)-1
    y=list(x)
    y[d]=(y[d]+(1 if j>0 else -1))%nr[d]
    return tuple(y)
def dist(x,y):
    return sum(min((i-j)%n,(j-i)%n) for i,j,n in zip(x,y,nr))
def raw(x,axis,fix,far):
    if x==start and axis==0:return quats[fix]
    if far and dist(x,start)>=4 and dist(x,step(start,1))>=4:return quats[(axis+3*sum(x)+1)%len(quats)]
    return quats[(axis+sum((j+1)*r for j,r in enumerate(x)))%len(quats)]
def color_path(x,steps,fixes,far,seam):
    value=quats[0]
    sg=1
    for j,fix in zip(steps,fixes,strict=True):
        if j==0:continue
        axis=abs(j)-1
        y=step(x,j)
        root=x if j>0 else y
        q=raw(root,axis,fix,far)
        value=mul(value,q if j>0 else inv(q))
        if seam[axis] and root[axis]==nr[axis]-1:sg=-sg
        x=y
    return sg*(4*value[0]**2-1)
@lru_cache(None)
def spin_trace(steps):
    x=unit
    for j in steps:x=x*hop[j]
    return s.trace(x)
def fixture_delta(k,far,seam):
    total=0
    for x,d in [(start,1),(step(start,1),-1)]:
        for seq in product(dirs,repeat=k-1):
            steps=(d,)+seq
            y=x
            for j in steps:y=step(y,j)
            if y!=x:continue
            spin=spin_trace(steps)
            if spin==0:continue
            for split in range(k):
                f1=(1,)+(2,)*(k-1-split)+(1,)*split
                f0=(2,)+f1[1:]
                total += spin*(color_path(x,steps,f1,far,seam)-color_path(x,steps,f0,far,seam))
    return total

some=False
for k in range(1,5):
    p0=fixture_delta(k,False,(False,False,False,True))
    some=some or p0!=0
    for f,ss in product([False,True],[(False,False,False,True),(True,True,True,True),(False,)*4]):
        chk('exact 4D Wilson local trace shift',fixture_delta(k,f,ss)==p0)
assert some
for label,n in counts.items():
    print(f'{label}: {n}')
