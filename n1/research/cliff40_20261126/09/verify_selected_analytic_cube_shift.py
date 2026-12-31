"""Exact rational finite contour/product, Gaussian matrix and side-budget controls."""
from fractions import Fraction as F
from math import comb,factorial
from random import Random
from itertools import product
rng=Random(2081431201)

def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items()if v}
def sc(a,s):return {k:v*s for k,v in a.items()if v*s}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            k=tuple(u+v for u,v in zip(i,j))
            c[k]=c.get(k,F(0))+x*y
    return {k:v for k,v in c.items()if v}
def moment(k,R):return F(0)if k%2 else 2*R**(k+1)/(k+1)
def beta(a,b):return F(factorial(a)*factorial(b),factorial(a+b+1))
def mon_lhs(j,k,R):
    return {(p,):F(comb(j,p))*(-1)**p*moment(j-p+k,R)for p in range(j+1)}
def mon_rhs(j,k,R):
    main={(p,):F(comb(k,p))*moment(j+k-p,R)for p in range(k+1)}
    sides={}
    for sig,orient in ((-1,1),(1,-1)):
        for a in range(j+1):
            for b in range(k+1):
                term=F(orient*comb(j,a)*comb(k,b)*(-1)**a)*(sig*R)**(j+k-a-b)*beta(a,b)
                sides=add(sides,{(a+b+1,):term})
    return add(main,sides) # lower + upper −
one_dim=0
for j in range(9):
    for k in range(9):
        for R in (F(1,3),F(2),F(7,4)):
            assert add(mon_lhs(j,k,R),{})==mon_rhs(j,k,R)
            one_dim+=1
def extend(a,i,n):return {tuple(k[0] if c==i else 0 for c in range(n)):v for k,v in a.items()if v}
overlap=0
for _ in range(300):
    n=rng.randint(1,3);R=F(rng.randint(1,5),3)
    # Coupled polynomial density and product of analytic factors sharing reads.
    P={tuple(rng.randrange(3)for i in range(n)):F(rng.randint(-4,4),5)for _ in range(5)}
    A={(0,)*n:F(1)}
    for _ in range(rng.randrange(1,4)):
        f={tuple(rng.randrange(2)for i in range(n)):F(rng.randint(-4,4),5)for _ in range(4)}
        A=mul(A,f)
    lhs={};rhs={}
    for j,x in P.items():
        for k,y in A.items():
            l={(0,)*n:x*y};r=l.copy()
            for i in range(n):
                l=mul(l,extend(mon_lhs(j[i],k[i],R),i,n))
                r=mul(r,extend(mon_rhs(j[i],k[i],R),i,n))
            lhs=add(lhs,l);rhs=add(rhs,r)
    assert lhs==rhs
    overlap+=1

def inv(A):
    n=len(A);B=[list(row)+[F(i==j)for j in range(n)]for i,row in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n)if B[k][i]);B[i],B[k]=B[k],B[i]
        a=B[i][i];B[i]=[v/a for v in B[i]]
        for j in range(n):
            if j!=i:
                a=B[j][i];B[j]=[v-a*w for v,w in zip(B[j],B[i])]
    return [r[n:]for r in B]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(x*y for x,y in zip(r,c))for c in zip(*B)]for r in A]
def ma(A,B):return [[x+y for x,y in zip(r,s)]for r,s in zip(A,B)]
def ms(A,s):return [[s*x for x in r]for r in A]
def sub(A,T,F0):return [[A[i][j]for j in F0]for i in T]
def I(n):return [[F(i==j)for j in range(n)]for i in range(n)]
cov=0
for _ in range(300):
    n=rng.randint(3,8);L=[[F(rng.randint(-5,5),7)for j in range(n)]for i in range(n)]
    C=ma(I(n),mm(L,tr(L)))
    inds=list(range(n));rng.shuffle(inds)
    t=rng.randint(1,n-1);T=inds[:t];F0=inds[t:]
    S=sorted(rng.sample(range(len(F0)),rng.randint(1,len(F0))))
    A=sub(C,F0,F0);B=sub(C,F0,T);E=sub(C,T,T)
    D=ma(A,ms(mm(mm(B,inv(E)),tr(B)),-1))
    K=inv(D)
    U=T+F0
    assert K==sub(inv(sub(C,U,U)),list(range(t,n)),list(range(t,n)))
    # conditional inverse (D_SS)^-1 also actual block of joint T∪S
    TS=T+[F0[i]for i in S]
    DS=sub(D,S,S)
    assert inv(DS)==sub(inv(sub(C,TS,TS)),list(range(t,len(TS))),list(range(t,len(TS))))
    # r=K(xF−μ) independent of held, Cov(r,xF)=I.
    Rmat=ma(sub(K,S,list(range(len(F0)))),ms(sub(K,S,list(range(len(F0)))),0))
    assert mm(Rmat,sub(D,list(range(len(F0))),S))==I(len(S))
    # Unconditional conditional mean r_S|x_S matrix = C_SS^-1.
    C_SS=sub(C,[F0[i]for i in S],[F0[i]for i in S])
    assert mm(mm(Rmat,sub(D,list(range(len(F0))),S)),inv(C_SS))==inv(C_SS)
    cov+=1

events=fees=owners=margins=0
for _ in range(1200):
    U=F(rng.randint(1,20),7);V=F(rng.randint(1,20),7);p=F(rng.randint(0,100),100)
    l=min(U*U*p,U*V)*F(rng.randint(0,100),100)
    assert l*l<=U**3*V*p
    events+=1
    d=F(rng.randint(0,19),30);s=F(2);N=rng.randrange(20);q=d/s
    assert sum(d*q**m for m in range(N+1))<=d/(1-q)
    assert sum((m+1)*q**m for m in range(N+1))<=1/(1-q)**2
    fees+=1
    c0=F(rng.randint(1,10),11);R=F(rng.randint(1,10),3)
    assert F(3,4)*c0*R**2/16-F(1,4)*3*c0*R**2/4<=-c0*R**2/8
    M=F(rng.randint(1,20),7);a=F(rng.randint(0,20),5);u=F(rng.randint(-40,40),7);rr=F(rng.randint(0,20),5)
    assert -u*u/(2*M)+rr*a*abs(u)<=M*a*a*rr*rr/2
    margins+=1
for _ in range(500):
    n=rng.randint(2,14);rosters=[set(rng.sample(range(n),rng.randrange(n+1)))for _ in range(rng.randint(1,12))]
    union=set().union(*rosters);owner={i:next(j for j,r in enumerate(rosters)if i in r)for i in union}
    w=[F(rng.randint(0,15),1000)for i in range(n)]
    def pr(xs):
        a=F(1)
        for x in xs:a*=x
        return a
    lhs=pr(1+w[i]for i in union)
    assigned=pr(1+w[i]for j in range(len(rosters))for i in union if owner[i]==j)
    over=pr(1+w[i]for r in rosters for i in r)
    assert lhs==assigned<=over
    owners+=1
print("one-dimensional exact contour",one_dim,"overlapping polynomial roster",overlap)
print("principal/conditional Gaussian matrices",cov,"shared event interpolation",events,
      "side/root geometric fees",fees,"side margin/offset",margins,"overlapping coordinate owners",owners)
