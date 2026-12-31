from fractions import Fraction as F
from itertools import product, combinations
from random import Random
rng=Random(143)
def subsets(n):
    return [tuple(i for i in range(n) if m&(1<<i)) for m in range(1<<n)]
switch_count=0
for trial in range(20):
    n=4; X=list(product((0,1),repeat=n))
    S=[(0,1),(1,2),(2,3),(0,2)]
    W=[{x:F(rng.randrange(1,6)) for x in product((0,1),repeat=len(s))} for s in S]
    def wt(e,x):return W[e][tuple(x[i] for i in S[e])]
    def dens(x):
        z=F(1)
        for e in range(len(S)):z*=wt(e,x)
        return z
    Z=sum(map(dens,X),F(0))
    f=lambda x:F(1+2*x[0]); g=lambda x:F(3-x[3])
    cov=sum(dens(x)*f(x)*g(x) for x in X)/Z-(sum(dens(x)*f(x) for x in X)/Z)*(sum(dens(x)*g(x) for x in X)/Z)
    connected=F(0); disconnected=F(0); total=F(0)
    for x,y in product(X,repeat=2):
        ws=[wt(e,x)*wt(e,y) for e in range(len(S))]
        ms=[]
        for e,s in enumerate(S):
            rr=[]
            for ss in subsets(len(s)):
                xx=list(x); yy=list(y)
                for i in ss: xx[s[i]],yy[s[i]]=yy[s[i]],xx[s[i]]
                rr.append(wt(e,xx)*wt(e,yy))
            ms.append(min(rr))
        sumw=F(0)
        for A in subsets(len(S)):
            v=F(1)
            for e in range(len(S)):v*=ws[e]-ms[e] if e in A else ms[e]
            sumw+=v
            reached={0}
            while True:
                R=reached|set().union(*(set(S[e]) for e in A if reached&set(S[e])))
                if R==reached:break
                reached=R
            pay=v*(f(x)-f(y))*(g(x)-g(y))/(2*Z*Z)
            if 3 in reached:connected+=pay
            else:disconnected+=pay
            total+=v/(Z*Z)
            # Inactive m terms unaffected and active entire supports swapped.
            xx=list(x);yy=list(y)
            for i in reached:xx[i],yy[i]=yy[i],xx[i]
            for e in A:assert wt(e,xx)*wt(e,yy)==ws[e]
            switch_count+=1
        assert sumw==dens(x)*dens(y)
    assert disconnected==0 and connected==cov and total==1
# Exact moments for correlated bad indicators and subset expansion.
for _ in range(100):
    k=4; D=subsets(k); mass=[F(rng.randrange(1,12)) for _ in D]; z=sum(mass)
    a=[F(rng.randrange(0,10),20) for _ in range(k)]
    b=[F(rng.randrange(0,10),20) for _ in range(k)]
    direct=F(0); expan=F(0)
    for B,p in zip(D,mass):
        v=F(1)
        for i in range(k):v*=a[i]+b[i]*(i in B)
        direct+=p*v/z
    for T in D:
        m=sum(p for B,p in zip(D,mass) if set(T)<=set(B))/z
        v=m
        for i in range(k):v*=b[i] if i in T else a[i]
        expan+=v
    assert direct==expan
# Exact overlap and replica witness count for arbitrary selected incidences.
for _ in range(500):
    n=8;k=rng.randrange(1,12)
    sets=[set(rng.sample(range(n),rng.randrange(1,4))) for _ in range(k)]
    D=max(sum(w in s for s in sets) for w in range(n))
    choices=[(rng.choice(tuple(s)),rng.randrange(2)) for s in sets]
    assert D*len(set(choices))>=k
# Actual clean plaquette witness rational quaternion (one common imaginary axis).
for t in [F(i,100) for i in range(1,21)]:
    g=((1-t*t)/(1+t*t),2*t/(1+t*t))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    gi=(g[0],-g[1]); I=(F(1),F(0))
    assert mul(g,gi)==I
    assert mul(gi,gi)==(mul(g,g)[0],-mul(g,g)[1])
    assert 1-mul(g,g)[0]>0
print(f'PASS {switch_count} exact fixed-pair active/inactive graph checks, 100 correlated subset products, 500 bounded-overlap witness counts, 20 clean mixed plaquettes')
