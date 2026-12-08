"""Exact finite nonabelian orbit/observation algebra, not the Wilson law."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from random import Random
rng=Random(852026)
counts=dict(group=0,channel=0,leaf=0,subset=0,cycles=0,orthogonal=0,
            contraction=0,bad=0,fourth=0,late=0,geometric=0,
            integral=0,price=0)
# Q8 represented by 0..3 =1,i,j,k, 4..7 negatives.
Q=range(8)
def mul(a,b):
    x,y=a%4,b%4
    s=(a//4)^(b//4)
    if x==0:return y+4*s
    if y==0:return x+4*s
    if x==y:return 4*(s^1)
    # oriented i*j=k, j*k=i, k*i=j.
    z=6-x-y
    return z+4*(s^int((x,y) not in ((1,2),(2,3),(3,1))))
def inv(a):return a if a%4==0 else a^4
def re(a):return 1 if a==0 else -1 if a==4 else 0
mt=[[mul(a,b) for b in Q] for a in Q]
for a,b,c in product(Q,repeat=3):
    assert mul(mul(a,b),c)==mul(a,mul(b,c))
    assert mul(a,inv(a))==0
    counts['group']+=1
t=F(2,5)
def delta(y,u):return re(mt[inv(y)][u])
for y,u,l in product(Q,repeat=3):
    assert sum(delta(y,mt[g][u]) for g in Q)==0
    assert sum(delta(y,mt[u][g]) for g in Q)==0
    assert sum(delta(z,u) for z in Q)==0
    assert sum(1+t*delta(z,u) for z in Q)==8
    assert 1+t*delta(y,u)>0
    counts['channel']+=1

def subset_orbit(V,edges,u,y):
    out=[0]*(1<<len(edges))
    for tail in product(Q,repeat=V-1):
        g=(0,*tail); nz=[]; sg=[]
        for e,(i,j) in enumerate(edges):
            a=mt[mt[g[i]][u[e]]][inv(g[j])]
            d=delta(y[e],a)
            if d:nz.append(e);sg.append(d)
        terms=[(0,1)]
        for e,d in zip(nz,sg):
            terms += [(m|(1<<e),a*d) for m,a in terms]
        for m,a in terms:out[m]+=a
    return [F(a,8**(V-1)) for a in out]
# Root-fixed gauge average exact for central input representatives; for leaf
# at root use full global averaging equivalence of central reps.
graphs=[(4,[(0,1),(1,2),(2,3)]),
        (4,[(0,1),(1,2),(2,3),(3,0)]),
        (5,[(0,1),(1,2),(2,3),(3,0),(1,4)])]
for V,es in graphs:
    for trial in range(18):
        u=[rng.choice((0,4)) for _ in es]
        y=[rng.randrange(8) for _ in es]
        out=subset_orbit(V,es,u,y)
        assert out[0]==1
        for m in range(1,len(out)):
            d=Counter(v for e,(i,j) in enumerate(es) if m&(1<<e) for v in (i,j))
            if 1 in d.values():
                assert out[m]==0
                counts['leaf']+=1
            else:
                assert m.bit_count()>=4
                counts['cycles']+=1
            counts['subset']+=1
        if len(es)>=4:
            Y=0;U=0
            for a in y[:4]:Y=mt[Y][a]
            for a in u[:4]:U=mt[U][a]
            assert out[15]==F(re(mt[inv(Y)][U]),4**3)
# On a closed oriented plaquette, exact analytic orbit coefficient from
# convolution identity, compare the entire output reference.
ys=list(product(Q,repeat=4))
C=[]
for y in ys:
    Y=0
    for a in y:Y=mt[Y][a]
    C.append(F(re(Y),4**3))
assert sum(C)==0
for j in range(4):
    partial=Counter()
    for y,c in zip(ys,C):
        partial[y[:j]+y[j+1:]]+=c
    assert not any(partial.values())
    counts['orthogonal']+=len(partial)
# Exact posterior contraction for the two central conjugacy classes.
for t in (F(1,16),F(1,4),F(2,5),F(3,4),F(9,10)):
    for p in (F(1,9),F(1,3),F(1,2),F(4,5)):
        f=[1-p,-p]; v=p*(1-p)
        eta=sum((t**4*c)**2 for c in C)/len(C)
        ell=[1+(2*p-1)*t**4*c for c in C]
        L=[2*p*(1-p)*t**4*c for c in C]
        assert sum(x*x for x in L)/len(C)<=eta*v
        assert sum((x-1)**2 for x in ell)/len(C)<=eta
        post=sum(n*n/e for n,e in zip(L,ell))/len(C)
        assert post<=8*eta*v
        counts['contraction']+=1
# General finite likelihood conditional bad set (uniform conditional L²
# assumption; not inferred from only unconditional mass).
for n,m in ((3,4),(5,7),(8,9)):
    for _ in range(40):
        prior=[F(rng.randrange(1,9)) for i in range(n)];Z=sum(prior)
        prior=[p/Z for p in prior]
        rows=[]
        for i in range(n):
            x=[F(rng.randrange(0,11)) for j in range(m)]
            if sum(x)==0:x[0]=1
            rows.append([m*a/sum(x) for a in x])
        f=[F(rng.randrange(-3,4)) for i in range(n)]
        mean=sum(a*b for a,b in zip(prior,f));f=[x-mean for x in f]
        var=sum(p*x*x for p,x in zip(prior,f))
        eta=max(sum((x-1)**2 for x in row)/m for row in rows)
        ell=[sum(prior[i]*rows[i][j] for i in range(n)) for j in range(m)]
        L=[sum(prior[i]*f[i]*rows[i][j] for i in range(n)) for j in range(m)]
        bad=[j for j in range(m) if ell[j]<F(1,2)]
        assert F(len(bad),m)<=4*eta
        good=sum(L[j]**2/ell[j] for j in range(m) if ell[j]>=F(1,2))/m
        small=sum(L[j]**2/ell[j] for j in bad if ell[j]>0)/m
        assert sum(x*x for x in L)/m<=eta*var
        assert good<=2*eta*var
        for row in rows:
            assert sum(row[j] for j in bad)/m<=6*eta
            counts['bad']+=1
        assert small<=6*eta*var and good+small<=8*eta*var
        counts['contraction']+=1
# Fourth moment support accounting: no singleton output coordinate survives.
for E in range(4,11):
    for _ in range(150):
        sets=[set(rng.sample(range(E),rng.randrange(4,E+1))) for i in range(4)]
        multiplicity=Counter(a for S in sets for a in S)
        if min(multiplicity.values())<2:continue
        n=sum(map(len,sets));k=len(multiplicity)
        assert n>=max(2*k,16) and n//2>=max(k,8)
        assert F(2,3)**(n//2)<=F(2,3)**max(k,8)
        counts['fourth']+=1
for _ in range(600):
    T=F(rng.randrange(1,20),rng.randrange(1,11))
    K=F(rng.randrange(0,20),rng.randrange(1,11))
    s=F(rng.randrange(0,30),rng.randrange(1,11));u=s*s
    if T*u<=3+K*s:
        assert u<=6/T+K*K/(T*T)
        counts['late']+=1
for a in range(1,12):
    r=F(a,12)
    for n in range(1,20):
        assert sum(r**j for j in range(n))==(1-r**n)/(1-r)<=1/(1-r)
        counts['geometric']+=1
# Exact antiderivative coefficient for t^-1 (t0/t)^(D/2) 2^-D.
for D in range(1,64):
    c=2*F(1,2)**D/D
    assert c*F(D,2)==F(1,2)**D
    counts['integral']+=1
for _ in range(500):
    a,T,M,V=[F(rng.randrange(1,16),rng.randrange(1,11)) for _ in range(4)]
    e=M*V*T**4/a**2
    assert (1/a**2)*M*V*T**4==e
    beta=F(rng.randrange(1,17))
    e=M*V*T**4/(a*a*beta)
    assert (1/a**2)*M*(V*T**4/beta)==e
    counts['price']+=1
print("PASS exact finite orbit observation and localization algebra:",counts)
