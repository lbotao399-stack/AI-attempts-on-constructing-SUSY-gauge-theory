"""Exact rational algebra diagnostics: one marked old bank, CAR compression, outer product."""
from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(321)
def add(a,b):
    out=dict(a)
    for k,v in b.items():out[k]=out.get(k,Q(0))+v
    return {k:v for k,v in out.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def wedge(a,b):
    out={}
    for u,A in a.items():
        for v,B in b.items():
            if u&v:continue
            inv=sum((v&((1<<j)-1)).bit_count() for j in range(4) if u>>j&1)
            out[u|v]=out.get(u|v,Q(0))+A*B*(-1)**inv
    return {k:v for k,v in out.items() if v}
def rad(a,h):return sum(abs(v)*h**k.bit_count() for k,v in a.items())
def sgn(x,y,odd):
    return (-1)**sum(((y&odd)&((1<<j)-1)).bit_count() for j in range(3) if (x&odd)&(1<<j))
def conv(A,B,odd):
    C={}
    for x,a in A.items():
        for y,b in B.items():
            if x&y:continue
            C[x|y]=add(C.get(x|y,{}),scale(wedge(a,b),sgn(x,y,odd)))
    return C
for _ in range(80):
    n=rng.randrange(1,5);odd=rng.randrange(8)&6 # label 0 main source even
    banks=[]
    for i in range(n):
        bank={}
        for x in range(8):
            if rng.randrange(2):continue
            bank[x]={rng.randrange(16):Q(rng.randrange(-4,5),5),rng.randrange(16):Q(rng.randrange(-4,5),7)}
        banks.append(bank)
    A={0:{0:Q(1)}}
    for F in banks:A=conv(A,F,odd)
    J=rng.randrange(4)*2+1
    h=Q(2);rho=Q(3,2)
    maj=Q(0);summed={};num=0
    labels=[j for j in range(3) if J>>j&1]
    for assignment in product(range(n),repeat=len(labels)):
        masks=[0]*n
        for j,i in zip(labels,assignment):masks[i]|=1<<j
        assert sum(bool(m&1) for m in masks)==1
        p={0:Q(1)};m=0;v=Q(1)
        for F,x in zip(banks,masks):
            f=F.get(x,{})
            p=scale(wedge(p,f),sgn(m,x,odd));m|=x
            v*=rad(f,h)
        summed=add(summed,p);maj+=v;num+=1
    assert summed==A.get(J,{})
    assert rad(summed,rho)<=maj
print('PASS 80 exact ordered external subset products; compulsory even mark occurs once')
# Stable local CAR using exact maps on occupation bitstates.
def op(word,N=3):
    out={}
    # operator multiplication left-to-right acts on vectors right-to-left
    for s in range(1<<N):
        t=s;c=1
        for i,cr in reversed(word):
            occ=t>>i&1
            if occ==cr:c=0;break
            c*=(-1)**(t&((1<<i)-1)).bit_count()
            t^=1<<i
        if c:out[s]=(t,c)
    return out
def compress(word):
    s=(-1)**sum(word[i][0]>word[j][0] for i in range(len(word)) for j in range(i+1,len(word)))
    new=[]
    for i in range(3):
        w=[(j,c) for j,c in word if j==i]
        if any(w[j][1]==w[j+1][1] for j in range(len(w)-1)):return 0,()
        if len(w)>=3:w=w[:1] if len(w)%2 else w[:2]
        new+=w
    return s,tuple(new)
for _ in range(200):
    word=tuple((rng.randrange(3),rng.randrange(2)) for i in range(rng.randrange(1,10)))
    sign,u=compress(word)
    assert len(u)<=len(word)
    assert op(word)==({s:(t,c*sign) for s,(t,c) in op(u).items()} if sign else {})
print('PASS 200 exact original stable CAR compression length and finite representation identities')
# Conditional reference product at fixed genuine outer tags; synthetic finite
# reference weights and variable means, not a physical Gaussian/root replay.
for _ in range(100):
    def value(x,t,z,coeff):
        mu=coeff[0]*x+coeff[1]*t
        a=mu+z
        return coeff[2]+a*a
    A=[Q(rng.randrange(-4,5),5) for j in range(3)]
    B=[Q(rng.randrange(-4,5),5) for j in range(3)]
    states=list(product((-1,1),repeat=3))
    eA=sum(value(*s,A) for s in states)/8;eB=sum(value(*s,B) for s in states)/8
    both=sum(value(*s,A)*value(*t,B) for s in states for t in states)/64
    assert both==eA*eB
print('PASS 100 exact conditioned mean/reference block product diagnostics')
