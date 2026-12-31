"""Exact finite Grassmann grade controls; not a physical-chart proof."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from math import factorial
rng=Random(143)

# Canonical exterior algebra by occupied index bit mask.
def add(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=c.get(k,Q(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,c):
    return {k:v*c for k,v in a.items() if v*c}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            inv=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
            c[i|j]=c.get(i|j,Q(0))+(-1)**inv*x*y
    return {k:v for k,v in c.items() if v}
def exp(a,n):
    c={0:Q(1)};t={0:Q(1)}
    for k in range(1,n+1):
        t=scale(mul(t,a),Q(1,k));c=add(c,t)
    assert not mul(t,a)
    return c
def log(a,n):
    b=add(a,{0:Q(-1)});t={0:Q(1)};c={}
    for k in range(1,n+1):
        t=mul(t,b);c=add(c,scale(t,Q((-1)**(k+1),k)))
    assert not mul(t,b)
    return c
def deg(a,k):
    return {i:v for i,v in a.items() if i.bit_count()==2*k}
def norm(a,R=Q(1),h=Q(2,3)):
    return sum(abs(v)*R**(i.bit_count()//2)*h**i.bit_count() for i,v in a.items())

def bilinear(n):
    return {(1<<i)|(1<<j):Q(rng.randrange(-2,3),rng.randrange(1,5))
            for i,j in combinations(range(n),2) if rng.randrange(3)==0}
cases=0
for n in (6,8,10):
    for trial in range(16):
        J=bilinear(n); D1=bilinear(n);D2=bilinear(n);p=Q(trial+1,18)
        E1=add(J,D1);E2=add(J,D2)
        Z=add(scale(exp(E1,n//2),p),scale(exp(E2,n//2),1-p))
        ZD=add(scale(exp(D1,n//2),p),scale(exp(D2,n//2),1-p))
        assert Z==mul(exp(J,n//2),ZD)
        L=log(Z,n//2)
        assert L==add(J,log(ZD,n//2))
        m=add(scale(D1,p),scale(D2,1-p))
        s=add(scale(mul(D1,D1),p),scale(mul(D2,D2),1-p))
        assert deg(L,1)==add(J,m)
        assert deg(L,2)==scale(add(s,scale(mul(m,m),-1)),Q(1,2))
        for R in [Q(1),Q(2),Q(7,2),Q(9)]:
            high={i:v for i,v in L.items() if i.bit_count()>=6}
            # deterministic reference is degree two, so only log ZD needed.
            assert norm(high)<=norm(log(ZD,n//2),R)/R**3
            # local cold polynomial, degree bound from n generators.
            d=n//2; x=R*norm(D1)
            assert norm(exp(D1,d),R)<=(d+1)*(1+x)**d
        cases+=1
# Explicit quartic survives even when mean zero: D=±(χ1χ2+χ3χ4).
D={3:Q(1),12:Q(1)}
Z=scale(add(exp(D,2),exp(scale(D,-1),2)),Q(1,2))
assert not deg(log(Z,2),1) and deg(log(Z,2),2)=={15:Q(1)}
print(f"PASS: {cases} exact complete exterior algebra reference/connected-log cases; 192 grade/cold bounds; nonzero zero-mean quartic negative control")
