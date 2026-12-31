"""Exact finite Gaussian/exterior controls, not a physical lattice simulation."""
from fractions import Fraction as F
from random import Random
from math import factorial
rng=Random(143208)
N=6; M=4
zero={}; one={(0,0):F(1)}

def plus(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,s):return {k:v*s for k,v in a.items() if v*s}
def mul(a,b):
    c={}
    for (ma,ya),v in a.items():
      for (mb,yb),w in b.items():
        if ma&mb:continue
        p=sum((mb&((1<<i)-1)).bit_count() for i in range(N+M) if ma>>i&1)
        k=(ma|mb,ya+yb)
        c[k]=c.get(k,F(0))+(-1)**p*v*w
    return {k:v for k,v in c.items() if v}
def esum(xs):
    c={}
    for x in xs:c=plus(c,x)
    return c
def exp(a):
    # Every term here has positive exterior degree.
    assert all(mask for mask,y in a)
    p=one;c=one
    for k in range(1,N+M+1):
        p=mul(p,a);c=plus(c,scale(p,F(1,factorial(k))))
    assert not mul(p,a)
    return c
def gen(i):return {(1<<i,0):F(1)}
def ytimes(a):return {(m,j+1):v for (m,j),v in a.items()}
def gauss(a,K):
    c={}
    for (m,j),v in a.items():
        if j%2:continue
        moment=K**(j//2)
        for k in range(1,j,2):moment*=k
        c[(m,0)]=c.get((m,0),F(0))+v*moment
    return {k:v for k,v in c.items() if v}
def fermion(a):
    top=((1<<M)-1)<<N
    return {(m^top,0):v for (m,y),v in a.items() if m&top==top and y==0}
def mm(A,B):
    return [[esum(mul(A[i][k],B[k][j]) for k in range(M)) for j in range(M)]for i in range(M)]
def ma(A,B):return [[plus(A[i][j],B[i][j]) for j in range(M)]for i in range(M)]
def ms(A,s):return [[scale(a,s)for a in row]for row in A]
def pf(A):
    return esum([mul(A[0][1],A[2][3]),scale(mul(A[0][2],A[1][3]),-1),mul(A[0][3],A[1][2])])
def rc():return F(rng.randint(-2,2),rng.randint(1,4))
def row(ids):return [esum(scale(gen(j),rc()) for j in ids)for _ in range(M)]
def const(x):return scale(one,x)

fixtures=0
for trial in range(24):
    K=F(rng.randrange(1,5),rng.randrange(1,5))
    a,b=F(rng.randrange(1,5)),F(rng.randrange(1,5))
    A=[[const(0)for _ in range(M)]for _ in range(M)]
    A[0][1]=const(a);A[1][0]=const(-a);A[2][3]=const(b);A[3][2]=const(-b)
    S=[[const(0)for _ in range(M)]for _ in range(M)]
    S[0][1]=const(-1/a);S[1][0]=const(1/a);S[2][3]=const(-1/b);S[3][2]=const(1/b)
    # Two canonical tags, four current tags. Random fixed mean and slope rows.
    o=row(range(2));mean=row(range(2,N));l=row(range(2,N));j=[plus(x,y)for x,y in zip(o,mean)]
    lam=[gen(N+i)for i in range(M)]
    contact=scale(mul(gen(0),gen(1)),rc())
    free=scale(esum(mul(mul(lam[i],A[i][k]),lam[k]) for i in range(M)for k in range(M)),F(-1,2))
    lin=esum(mul(lam[i],plus(j[i],ytimes(l[i])))for i in range(M))
    direct=scale(fermion(gauss(exp(esum([free,lin,contact])),K)),1/(a*b))
    D=[[scale(mul(l[i],l[k]),K)for k in range(M)]for i in range(M)]
    assert all(plus(D[i][k],D[k][i])=={} for i in range(M)for k in range(M))
    AD=ma(A,D)
    # Leading scalar Gaussian completion before fermion integration.
    done=scale(esum(mul(mul(lam[i],AD[i][k]),lam[k])for i in range(M)for k in range(M)),F(-1,2))
    done=esum([done,contact,esum(mul(lam[i],j[i])for i in range(M))])
    assert direct==scale(fermion(exp(done)),1/(a*b))
    # Full Pf ratio and finite nilpotent dressed inverse, all mixed grades.
    SD=mm(S,D); identity=[[const(int(i==k))for k in range(M)]for i in range(M)]
    p=identity;inv=identity
    for d in range(1,N//2+1):
        p=ms(mm(p,SD),-1);inv=ma(inv,p)
    assert mm(ma(identity,SD),inv)==identity
    dressed=mm(inv,S)
    exponent=plus(contact,scale(esum(mul(mul(j[i],dressed[i][k]),j[k])for i in range(M)for k in range(M)),F(-1,2)))
    doubled=mul(scale(pf(AD),1/(a*b)),exp(exponent))
    assert direct==doubled
    fixtures+=1

# Generalized absolute Laurent versus deviation grading and extra mean fees.
grades=0
for n in range(10):
    eta=F(1,100*(n+5))
    for k in range(n+1):
      assert 3*eta*(k+3)<=F(3,100)
      for _ in range(200):
        orders=[rng.randrange(6) for i in range(k)];r=rng.randrange(5)
        N0=sum(orders)+r;c=orders.count(0);z=sum(max(i-1,0)for i in orders)+r
        assert N0-k==z-c
        if z<=2:assert N0<=k+2
        if z>2 and N0<=k+2:assert c>=1 and z>=3
        grades+=1
print("PASS",fixtures,"exact full mixed Gaussian/doubled Pf fixtures;",grades,"general Laurent grades; cutoff margin every n<10")


def pinv(a):
    assert a.get((0,0))==1
    h=plus(a,scale(one,-1)); p=one; out=one
    for i in range(1,N+1):
        p=mul(p,scale(h,-1));out=plus(out,p)
    assert mul(a,out)==one
    return out

def scalar_body(a):return {(0,0):a[(0,0)]} if (0,0) in a else {}
def pospart(a):return plus(a,scale(scalar_body(a),-1))
def sub(a,b):return plus(a,scale(b,-1))
def replace(X,lamb,ynew):
    out={}
    for (mask,ypow),coef in X.items():
        term=const(coef)
        for i in range(N+M):
            if mask>>i&1:term=mul(term,gen(i)if i<N else lamb[i-N])
        for j in range(ypow):term=mul(term,ynew)
        out=plus(out,term)
    return out

jointchecks=0
for trial in range(12):
    K=F(rng.randrange(1,4),rng.randrange(1,4));a,b=F(rng.randrange(1,4)),F(rng.randrange(1,4))
    A=[[const(0)for _ in range(M)]for _ in range(M)]
    A[0][1]=const(a);A[1][0]=const(-a);A[2][3]=const(b);A[3][2]=const(-b)
    S=[[const(0)for _ in range(M)]for _ in range(M)]
    S[0][1]=const(-1/a);S[1][0]=const(1/a);S[2][3]=const(-1/b);S[3][2]=const(1/b)
    j=[plus(x,y)for x,y in zip(row(range(2)),row(range(2,N)))];l=row(range(2,N))
    lam=[gen(N+i)for i in range(M)]
    contact=scale(mul(gen(0),gen(1)),rc())
    free=scale(esum(mul(mul(lam[i],A[i][k]),lam[k])for i in range(M)for k in range(M)),F(-1,2))
    lin=esum(mul(lam[i],plus(j[i],ytimes(l[i]))) for i in range(M))
    lead=exp(esum([free,lin,contact]))
    def orig(X):return scale(fermion(gauss(mul(lead,X),K)),1/(a*b))
    R=orig(one);Ri=pinv(R)
    D=[[scale(mul(l[i],l[k]),K)for k in range(M)]for i in range(M)]
    AD=ma(A,D)
    sd=mm(S,D);oneM=[[const(int(i==k))for k in range(M)]for i in range(M)]
    power=oneM;inv=oneM
    for r in range(1,N//2+1):
        power=ms(mm(power,sd),-1);inv=ma(inv,power)
    G=mm(inv,S);v=[esum(mul(G[i][k],j[k])for k in range(M))for i in range(M)]
    lnew=[plus(x,y)for x,y in zip(lam,v)]
    ynew=plus(ytimes(one),scale(esum(mul(lnew[i],l[i])for i in range(M)),K))
    dlead=exp(scale(esum(mul(mul(lam[i],AD[i][k]),lam[k])for i in range(M)for k in range(M)),F(-1,2)))
    pfinv=pinv(scale(pf(AD),1/(a*b)))
    def tilted(X):
        f=replace(X,lnew,ynew)
        return mul(pfinv,scale(fermion(gauss(mul(dlead,f),K)),1/(a*b)))
    # Actual-shaped finite local perturbation terms: scalar density, variable
    # fermion precision, source-linear row and direct scalar contact.
    P1=esum([scale(ytimes(ytimes(ytimes(one))),rc()),scale(ytimes(one),rc()),
             scale(ytimes(mul(lam[0],lam[1])),rc()),
             scale(ytimes(ytimes(mul(lam[2],gen(4)))),rc()),
             scale(ytimes(mul(gen(0),gen(1))),rc())])
    P2=esum([scale(ytimes(ytimes(ytimes(ytimes(one)))),rc()),
             scale(ytimes(ytimes(mul(lam[1],lam[3]))),rc()),
             scale(ytimes(ytimes(ytimes(mul(lam[3],gen(5))))),rc())])
    for X in (P1,P2,mul(P1,P1)):
        assert mul(Ri,orig(X))==tilted(X)
        jointchecks+=1
    l1=tilted(P1)
    l2=plus(tilted(P2),scale(sub(tilted(mul(P1,P1)),mul(l1,l1)),F(1,2)))
    a1=mul(Ri,orig(P1));a2=mul(Ri,orig(plus(P2,scale(mul(P1,P1),F(1,2)))))
    # The normalized scalar denominator is precisely source-zero relative
    # series of the same joint law, not a new free Gaussian normalizer.
    assert pospart(a1)==pospart(l1)
    assert pospart(sub(a2,scale(mul(a1,a1),F(1,2))))==pospart(l2)
    jointchecks+=2
print("PASS",jointchecks,"exact shifted joint mixed polynomial/normalized log controls")
