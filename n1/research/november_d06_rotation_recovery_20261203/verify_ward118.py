"""Finite exact checks only: N=128 DFT in F65537; separate rational transfer
and confluent two-arc dual at N=24. No sampled Wilson trajectories."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod
from collections import Counter
from sympy import Matrix, Rational, zeros, eye, diag

P0=65537; N=128; omega=pow(3,65536//N,P0); L=4
assert pow(omega,N,P0)==1 and pow(omega,N//2,P0)!=1
iv=lambda x:pow(x%P0,-1,P0)
def four(a,n):return sum(x*pow(omega,(-n*i)%N,P0) for i,x in enumerate(a))%P0
def fe(j,h):
    g=min(h%N,(-h)%N)
    return (1-g*iv(j))%P0 if g<j else 0
ker=[iv(N)*sum((2*fe(2*L,n)-fe(L,n))*pow(omega,(n*i)%N,P0) for n in range(N))%P0 for i in range(N)]
coll=[0,1,N-1]   # symmetric E. The real l1 proof uses 3*5*4/128<1/2.
assert 2*len(coll)*5*L < N
def conv(f):
    return [sum(ker[(t-x)%N]*v for x,v in enumerate(f))%P0 for t in range(N)]
A=Matrix([[int(i==j)-ker[(i-j)%N] for j in coll] for i in coll]).inv_mod(P0)
def project(f):
    tf=conv(f); c=A*Matrix([tf[i] for i in coll])
    u=list(f)
    for i,v in zip(coll,c):u[i]=(u[i]+int(v))%P0
    out=conv(u)
    for i in coll:out[i]=0
    return tuple(out)
def tone(n):return tuple(pow(omega,(n*t)%N,P0) for t in range(N))
def refl(f):return tuple(f[(-x)%N] for x in range(N))
cnt=Counter()
examples=[tone(n) for n in range(-2*L,2*L+1)]
examples+=[tuple((17*(t+j)**(2+j)+11*(t%9)**3)%P0 for t in range(N)) for j in range(5)]
for f in examples:
    g=project(f); assert all(g[i]==0 for i in coll) and project(refl(f))==refl(g)
    for n in range(-L,L+1):
        assert four(g,n)==four(f,n)
        cnt['band matches']+=1
    if not any(f[i] for i in coll): assert not any((f[i]-g[i])%P0 for i in coll)
# Tensor routing on source with separated input clock: Q transverse all selected modes vanish.
base=tuple((t**3+2*t+9)%P0 for t in range(N))
sep=tuple(0 if t in coll else v for t,v in enumerate(base))
for clock in range(4):
    sources=[sep if j==clock else base for j in range(4)]
    pp=[project(v) for v in sources]
    qq=[tuple((x-y)%P0 for x,y in zip(f,g)) for f,g in zip(sources,pp)]
    assert not any(qq[clock][t] for t in coll)
    for bits in product(range(2),repeat=4):
        if not any(bits):continue
        used=clock if any(bits[j] for j in range(4) if j!=clock) else (clock+1)%4
        a=[qq[j] if bits[j] else pp[j] for j in range(4)]
        assert all(a[used][t]==0 for t in coll)
        for moment in [(1,-2,3),(-4,1,2),(0,0,0)]:
            val=prod(four(a[j],n) for j,n in zip([q for q in range(4) if q!=used],moment))
            assert val%P0==0;cnt['routed transverse zeros']+=1
# Actual distinct native two bins/exact tensor axis cancellation with P4, nontrivial individual defects.
def co(n,t):return (pow(omega,(n*t)%N,P0)+pow(omega,(-n*t)%N,P0))*iv(2)%P0
# sin/i factor chosen consistently: σ=(χ−χ^-1)/(2i), i is primitive fourth root.
ii=pow(omega,N//4,P0)
def sn(n,t):return (pow(omega,(n*t)%N,P0)-pow(omega,(-n*t)%N,P0))*iv(2*ii)%P0
A1=project(tone(0)); AC=project([co(1,t) for t in range(N)])
@lru_cache(None)
def one(raised,pwr):
    v=AC if raised else A1
    return sum(x*(3+co(3,t))*(sn(1,t)+sn(2,t))**pwr for t,x in enumerate(v))%P0
@lru_cache(None)
def mm(v,a,b,j):
    return prod(one(q==j,[v,a,b,j].count(q)) for q in range(4))%P0
for v,a,b,j in product(range(4),repeat=4):
    if any([v,a,b,j].count(q)%2 for q in range(4)):assert mm(v,a,b,j)==0
    cnt['axis tensor parities']+=1
qs=(1,1,-2,3); tr=range(1,4); ks=sn(1,1)
def defects(n):
    v=[sn(j,1) for j in (n,)+qs[1:]]
    def lin(s,a,b):return sum(v[i]*mm(s,a,b,i) for i in range(4))%P0
    db=(sum(v[j]*lin(0,j,0) for j in tr)-v[0]*lin(0,0,0))*iv(ks**2)%P0
    dc=(sum(v[j]*v[a]*v[b]*lin(j,a,b) for j,a,b in product(tr,repeat=3))
       -v[0]*sum(v[j]*v[a]*lin(a,j,0) for j,a in product(tr,repeat=2)))*iv(ks**4)%P0
    return db,dc
b1,c1=defects(1);b2,c2=defects(2);kap=sn(2,1)**2*iv(ks**2)%P0
assert (b1 and b2 and c1 and c2 and kap != 1)
assert (-kap*b1+b2+c1-c2)%P0==0
# ±p frequency sparsity and static cancellation per original all-P wave.
for n in (1,2):
    for sig in (-1,1):
        cols=[project(tone(sig*x)) for x in (n,)+qs[1:]]
        assert sum(cols[0])%P0==0
        fk=[{k:four(c,k) for k in range(-L,L+1)} for c in cols[1:]]
        for p in product(range(-L,L+1),repeat=3):
            a=prod(f[k] for f,k in zip(fk,p))%P0
            assert (a!=0)==(p==tuple(sig*x for x in qs[1:]));cnt['forcing tests']+=1
# Rational genuine Fourier components on N2=24: n=4,6,8 (and negatives); sin(πt/3),sin(2πt/3)
# normalized by their nonzero basis sine to use entirely Q. Check jets for TWO different strictly positive gaps.
n2=24; x=[Rational(t,n2) for t in range(n2)]
baseF=[[1]*n2]
for cos,sin in [((2,1,-1,-2,-1,1),(0,1,1,0,-1,-1)),((1,0,-1,0),(0,1,0,-1)),
                ((2,-1,-1),(0,1,-1))]:
    baseF += [[cos[t%len(cos)] for t in range(n2)],[sin[t%len(sin)] for t in range(n2)]]
jet=[]
for q in (Rational(4,5),Rational(5,6)):
    for r in (0,1):
        jet.extend([[x[t]**r*q**t for t in range(n2)],[(1-x[t])**r*q**(n2-t) for t in range(n2)]])
b=Matrix(baseF+jet); nf=len(baseF)
mask=diag(*[int(3<=t<=n2-3) for t in range(n2)])
sel=diag(*([1]*nf+[0]*len(jet)))
G=b*mask*b.T
assert G.rank()==b.rows
dual=mask*b.T*G.inv()*sel*b
assert b*dual==sel*b and mask*dual==dual
rev=zeros(n2)
for t in range(n2): rev[t,(-t)%n2]=1
assert rev*dual==dual*rev
for f in baseF[1:]+[[1 if t==i else 0 for t in range(n2)] for i in (0,1,7,12)]:
    g=dual*Matrix(f)
    for row in jet:
        assert sum(a*z for a,z in zip(row,g))==0;cnt['real oriented gap jets']+=1
    for row in baseF:
        assert sum(a*z for a,z in zip(row,g))==sum(a*z for a,z in zip(row,f));cnt['real Fourier matches']+=1
# Two exact incl. return polynomial remainders near nonzero thermal ratios (ordinary t powers via jet).
for q in (Rational(4,5),Rational(5,6)):
    d=Rational(1,100);g=dual*Matrix(baseF[1])
    for revtime in (False,True):
        tt=[n2-t if revtime else t for t in range(n2)]
        near=sum(g[t]*(q*(1+d))**m for t,m in enumerate(tt))
        rem=sum(g[t]*q**m*((1+d)**m-1-m*d) for t,m in enumerate(tt))
        assert rem==near and near!=0;cnt['nonzero nearby remainders']+=1
print('R118 Ward exact finite checks passed:',dict(cnt),'; both-bin axis signed cancellation, real Gram rank',G.rows)
