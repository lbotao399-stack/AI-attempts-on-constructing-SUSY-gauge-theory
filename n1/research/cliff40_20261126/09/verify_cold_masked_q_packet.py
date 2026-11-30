"""Exact finite controls only, not physical lattice-law simulation."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
import random
rng=random.Random(143_208_36)

def rat(a=20,b=7):
    return F(rng.randint(-a,a),b)

def av(p,x):
    return sum((a*b for a,b in zip(p,x)), F(0))

def add(a,b):
    c=a.copy()
    for k,v in b.items(): c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,x): return {k:v*x for k,v in a.items() if v*x}
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            inv=sum((j&((1<<q)-1)).bit_count() for q in range(i.bit_length()) if i>>q&1)
            k=i|j
            c[k]=c.get(k,F(0))+(-1 if inv%2 else 1)*x*y
    return {k:v for k,v in c.items() if v}
def epol(even=False):
    return {i:rat() for i in rng.sample(range(32),7) if (not even or i.bit_count()%2==0)}
def eav(p,x):
    v={}
    for a,b in zip(p,x):v=add(v,scale(b,a))
    return v
def eprod(xs):
    v={0:F(1)}
    for x in xs:v=mul(v,x)
    return v

tower=held=replica=0
for _ in range(600):
    n=rng.randint(1,8)
    raw=[F(rng.randint(1,12)) for _ in range(n)]
    p=[v/sum(raw) for v in raw]
    a=[epol(True) for _ in p]; b=[epol() for _ in p]
    aa=eav(p,a); bb=eav(p,b)
    ab=eav(p,[mul(u,v) for u,v in zip(a,b)])
    cov=sub(ab,mul(aa,bb))
    q=epol(True); c=epol(True)
    g=rng.choice((0,1))
    rhs=add(mul(c,bb),mul(sub(q,c),bb))
    rhs=add(rhs,scale(eav(p,[mul(sub(u,q),v) for u,v in zip(a,b)]),1-g))
    rhs=add(rhs,scale(mul(sub(aa,q),bb),g))
    rhs=add(rhs,scale(cov,g))
    assert rhs==ab
    tower+=1
    r=epol(); rr=eav(p,[r for _ in p])
    assert sub(eav(p,[mul(u,r) for u in a]),mul(aa,rr))=={}
    held+=1
    two={}
    for i,j in product(range(n),repeat=2):
        two=add(two,scale(mul(sub(a[i],a[j]),sub(b[i],b[j])),p[i]*p[j]/2))
    assert two==cov
    replica+=1
tel=0
for _ in range(500):
    n=rng.randint(0,7)
    a=[epol() for _ in range(n)];b=[epol() for _ in range(n)]
    rhs={}
    for i in range(n):
        rhs=add(rhs,eprod(b[:i]+[sub(a[i],b[i])]+a[i+1:]))
    assert sub(eprod(a),eprod(b))==rhs
    tel+=1

# Covariance tail algebra and probability-ratio control using two distinct
# normalized positive finite laws (independent local conditional replicas).
tail=0
for _ in range(1000):
    n=rng.randint(1,8)
    p=[F(rng.randint(1,12)) for _ in range(n)]
    p=[x/sum(p) for x in p]
    w=[F(rng.randint(5,15),10) for _ in range(n)]
    den=av(p,w)
    z=[a*b/den for a,b in zip(p,w)]
    x=[rat() for _ in p];y=[rat() for _ in p];xy=[a*b for a,b in zip(x,y)]
    mf,mr,mfr=[av(p,v) for v in (x,y,xy)]
    df,dr,dfr=[av(z,v)-av(p,v) for v in (x,y,xy)]
    cov=av(z,xy)-av(z,x)*av(z,y)
    assert cov==mfr-mf*mr+dfr-df*mr-mf*dr-df*dr
    a=max(map(abs,x));b=max(map(abs,y))
    # t is any bound for variation against compact bounded payoff.
    t=sum(abs(q-r) for q,r in zip(p,z))
    assert abs(cov-(mfr-mf*mr))<=a*b*(3*t+t*t)
    bad={i for i in range(n) if rng.randrange(3)==0}
    tt=sum(z[i] for i in bad)
    aa=max((abs(x[i]) for i in range(n) if i not in bad),default=F(0))
    bb=max((abs(y[i]) for i in range(n) if i not in bad),default=F(0))
    assert abs(cov)<=2*aa*bb+3*a*b*tt
    tail+=1

# Exact packet fee, mark variants, and reserved share extraction.
fee=stamp=0
for _ in range(2400):
    n=rng.randint(0,40)
    A,B,C=(abs(rat()) for i in range(3))
    variants=1+n*A+n*B+n*n*A*B+n*C
    J=(1+n*A)*(1+n*B)*(1+n*C)
    assert variants<=J<=((1+A)*(1+B)*(1+C))**n
    fee+=1
    if n:
        r=F(rng.randint(1,100),100)
        assert r**n<=r
        stamp+=1

# Typed seed-witness geometry on small periodic max-distance tori.
# Actual project uses 4D; these are finite combinatorial surrogates only.
geom=0
for N in (7,9,13):
    pts=list(product(range(N),repeat=2))
    def d(x,y):return max(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
    for _ in range(80):
        seeds=[(rng.choice(pts),rng.randrange(3)) for i in range(rng.randint(1,7))]
        seeds=list(dict.fromkeys(seeds)) # distinct typed original shares
        balls=[{x for x in pts if d(x,s[0])<=2} for s in seeds]
        comps=[]
        for i,ball in enumerate(balls):
            hits=[k for k,(_,b) in enumerate(comps) if ball&b]
            inds={i}; merged=set(ball)
            for k in reversed(hits):
                ii,bb=comps.pop(k);inds|=ii;merged|=bb
            comps.append((inds,merged))
        for o in pts:
            witnesses=[i for i,s in enumerate(seeds) if d(o,s[0])<=1]
            if not witnesses:continue
            Y={x for x in pts if d(o,x)<=1}
            owners={k for k,(ii,b) in enumerate(comps) for i in witnesses if i in ii and Y<=b}
            assert len(owners)==1
            geom+=1

# Fixed-degree distinct tag extraction, and whole-selected charge factor.
grade=charge=exitcost=0
for _ in range(650):
    n=rng.randint(0,10);d=rng.randint(0,5)
    x=[abs(rat()) for i in range(n)]
    for k in range(d+1):
        ek=sum((__import__("math").prod(t) for t in combinations(x,k)),F(0))
        assert ek<=sum(x,F(0))**k/F(factorial(k))
        grade+=1
    C,D,H=(abs(rat()) for i in range(3))
    T=C*(1+D)*F(rng.randint(0,20),20)
    assert ((1+H)*(1+T))**d<=((1+H)*(1+C))**d*(1+D)**d
    charge+=1
    A=abs(rat())+1
    B=A*F(rng.randint(0,10),40);E=A*F(rng.randint(0,10),40)
    assert -A+B+E<=-A/2
    exitcost+=1

# Actual shape of scalar Q contact: Berezin integral over lambda at fixed U.
# Variable order lambda_0..3, zeta_0..2, theta (all odd).
def var(i): return {1<<i:F(1)}
def exp_nil(a,maxd):
    rr={0:F(1)}; t=rr
    for n in range(1,maxd+1):
        t=scale(mul(t,a),F(1,n))
        if not t: break
        rr=add(rr,t)
    return rr
def berezin(a):
    # lambda variables are ordered at left, integrate lambda top.
    return {i^15:z for i,z in a.items() if i&15==15}
def zgrade(a,k):
    return {i:z for i,z in a.items() if (i&0b1110000).bit_count()==k}
ber=0
for _ in range(200):
    # A compact finite Gaussian surrogate, nonsingular Pf.
    s=add(scale(mul(var(0),var(1)),F(2)),mul(var(2),var(3)))
    base=exp_nil(s,2)
    B={}
    for r in range(3):
        for i in range(4): B=add(B,scale(mul(var(4+r),var(i)),rat()))
    W=exp_nil(B,3)
    q={}
    for r in range(3):q=add(q,scale(mul(var(7),var(4+r)),rat()))
    lhs=zgrade(berezin(eprod([base,W,q])),3)
    rhs=mul(zgrade(berezin(eprod([base,W])),2),q)
    assert lhs==rhs
    ber+=1
# Quadratic-Q shape can cross the two fermionic sources; replacing the
# joint Wick coefficient by separate normalized expectations is invalid.
s=mul(var(0),var(1));base=add({0:F(1)},s)
B1=mul(var(4),var(0));B2=mul(var(5),var(1))
Q=mul(mul(var(7),var(6)),s)
def berezin2(a):return {i^3:z for i,z in a.items() if i&3==3}
assert berezin2(eprod([base,B1,B2,Q]))=={}
assert mul(berezin2(eprod([base,B1,B2])),berezin2(mul(base,Q)))!={}
trees=0
for _ in range(500):
    K=abs(rat())+1
    q=F(rng.randint(0,19),20)
    a,b,c=(abs(rat()) for i in range(3))
    n=rng.randint(0,15)
    lhs=sum((c*(m+1)+K*a*b*(m+1)*(m+2))*q**m for m in range(n+1))
    rhs=c/(1-q)**2+2*K*a*b/(1-q)**3
    assert lhs<=rhs
    # Exact finite-tail formulas for both generating sums.
    e1=q**(n+1)*((n+2)-(n+1)*q)/(1-q)**2
    e2=q**(n+1)*((n+2)*(n+3)-2*(n+1)*(n+3)*q+(n+1)*(n+2)*q*q)/(1-q)**3
    assert rhs-lhs==c*e1+K*a*b*e2
    eta=F(rng.randint(1,20),100)
    r=min(F(1),eta/(4*(1+a+b+c)))
    assert r*a+r*b+r*r*c<=eta
    trees+=1
# Omitted mixed term and exact Gaussian moment surrogate (no sampling).
assert F(1)==av([F(1,2),F(1,2)],[F(1),F(1)])
assert av([F(1,2),F(1,2)],[F(-1),F(1)])==0
assert 3-1*1==2
print("joint tower/held/replica",tower,held,replica,"ordered exterior telescope",tel)
print("covariance tails/moderate replicas",tail,"packet fees",fee,"forced stamps",stamp,"typed geometry",geom)
print("Hermite grade",grade,"whole charge",charge,"exit quarter",exitcost,"Berezin scalar Q",ber,"two-mark tree",trees,"negative controls 3")
