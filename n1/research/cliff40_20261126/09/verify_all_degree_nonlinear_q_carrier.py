"""Exact finite full nonlinear/marked mixed completion and budget algebra.
Finite controls, not physical lattice admission or simulation.
"""
from fractions import Fraction as F
from random import Random
from math import factorial
from itertools import combinations
rng=Random(14320878)
N=6; M=4 # theta, two canonical tags, three Ward tags; four lambda
one={(0,0):F(1)}
def plus(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,s):return {k:v*s for k,v in a.items() if v*s}
def sub(a,b):return plus(a,scale(b,-1))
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
def eprod(xs):
    c=one
    for x in xs:c=mul(c,x)
    return c
def exp(a):
    assert all(mask for mask,y in a)
    p=one;c=one
    for k in range(1,N+M+1):
        p=mul(p,a);c=plus(c,scale(p,F(1,factorial(k))))
        if not p:break
    return c
def pinv(a):
    body=a[(0,0)];h=sub(scale(a,1/body),one);p=one;c=one
    for _ in range(1,N+M+1):
        p=mul(p,scale(h,-1));c=plus(c,p)
        if not p:break
    return scale(c,1/body)
def log(a):
    assert a[(0,0)]==1;h=sub(a,one);p=one;c={}
    for i in range(1,N+M+1):
        p=mul(p,h);c=plus(c,scale(p,F((-1)**(i-1),i)))
        if not p:break
    return c
def gen(i):return {(1<<i,0):F(1)}
def const(x):return scale(one,x)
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
    return [[esum(mul(A[i][k],B[k][j]) for k in range(M)) for j in range(M)] for i in range(M)]
def ma(A,B):return [[plus(A[i][j],B[i][j]) for j in range(M)]for i in range(M)]
def ms(A,s):return [[scale(a,s) for a in row]for row in A]
def pf(A):
    return esum([mul(A[0][1],A[2][3]),scale(mul(A[0][2],A[1][3]),-1),mul(A[0][3],A[1][2])])
def rc():return F(rng.randint(-2,2),rng.randint(1,4))
def row(ids):return [esum(scale(gen(j),rc()) for j in ids) for _ in range(M)]
def subst(X,lamb,ynew):
    out={}
    for (mask,k),v in X.items():
        z=const(v)
        for j in range(N+M):
            if mask>>j&1:z=mul(z,gen(j) if j<N else lamb[j-N])
        for _ in range(k):z=mul(z,ynew)
        out=plus(out,z)
    return out

fixtures=means=0
for trial in range(32):
    K=F(rng.randrange(1,5),rng.randrange(1,5))
    a,b=F(rng.randrange(1,5)),F(rng.randrange(1,5))
    A=[[{} for _ in range(M)]for _ in range(M)]
    A[0][1]=const(a);A[1][0]=const(-a);A[2][3]=const(b);A[3][2]=const(-b)
    S=[[{} for _ in range(M)]for _ in range(M)]
    S[0][1]=const(-1/a);S[1][0]=const(1/a);S[2][3]=const(-1/b);S[3][2]=const(1/b)
    o=row((1,2));mean=row((3,4,5));l=row((3,4,5));j=[plus(x,y)for x,y in zip(o,mean)]
    lam=[gen(N+i)for i in range(M)];theta=gen(0);yy=ytimes(one)
    contact=scale(mul(gen(1),gen(2)),rc())
    free=scale(esum(eprod([lam[i],A[i][k],lam[k]]) for i in range(M)for k in range(M)),F(-1,2))
    lin0=esum(mul(lam[i],j[i]) for i in range(M))
    kform=esum(mul(lam[i],l[i]) for i in range(M));delta=scale(kform,K)
    D=[[scale(mul(l[i],l[k]),K) for k in range(M)]for i in range(M)]
    AD=ma(A,D)
    kck=scale(mul(kform,kform),K/2)
    fD=scale(esum(eprod([lam[i],AD[i][k],lam[k]]) for i in range(M)for k in range(M)),F(-1,2))
    assert plus(free,kck)==fD
    # All Ward tags at once: same tags in linear and actual cubic rows.
    t=F(rng.randint(0,3),7)
    cub={}
    q0={};qt={}
    for r in (3,4,5):
        ls=rng.choice(list(combinations(range(M),3)))
        cub=plus(cub,scale(eprod([gen(r)]+[lam[i] for i in ls]),t*rc()/2))
        i,jj=rng.choice(list(combinations(range(M),2)))
        q2=eprod([gen(r),lam[i],lam[jj]])
        a0,a1=rc(),rc()
        m,sl,quad=rc(),rc(),rc()
        x0=plus(const(m),scale(yy,sl))
        xt=plus(x0,scale(mul(yy,yy),t*quad))
        qscalar=gen(r)
        Q0=plus(scale(q2,a0),mul(qscalar,mul(x0,x0)))
        # physical type interpolation: link λ², scalar X²,
        # cubic K λ² = 2t X λ², cubic Q g² λ⁴ = 4t².
        Qt=esum([scale(q2,a0),scale(mul(yy,q2),t*a1),mul(qscalar,mul(xt,xt)),
                  scale(mul(q2,xt),2*t),scale(eprod([qscalar]+lam),4*t*t)])
        q0=plus(q0,Q0);qt=plus(qt,Qt)
        # Leading scalar Q moment after same nilpotent shift.
        shiftedx=plus(const(m),scale(delta,sl))
        assert gauss(subst(mul(x0,x0),lam,plus(yy,delta)),K)==plus(mul(shiftedx,shiftedx),const(K*sl*sl))
        means+=1
    # Include genuine additional polynomial perturbations; varying precision
    # is not counted as a separate Pf density.
    residual=esum([cub,scale(mul(yy,mul(lam[0],lam[1])),t*rc()),
                   scale(eprod([mul(yy,yy),gen(3),lam[2]]),t*rc())])
    W=exp(residual)
    U=mul(W,plus(one,mul(theta,qt)))
    direct=scale(fermion(gauss(mul(exp(esum([free,lin0,contact,mul(yy,kform)])),U),K)),1/(a*b))
    Um=gauss(subst(U,lam,plus(yy,delta)),K)
    scalar_completed=scale(fermion(mul(exp(esum([fD,lin0,contact])),Um)),1/(a*b))
    assert direct==scalar_completed
    # Full dressed finite inverse/Pf/mean completion, every source monomial.
    SD=mm(S,D);identity=[[const(int(i==j0))for j0 in range(M)]for i in range(M)]
    power=identity;inv=identity
    for _ in range(1,N//2+1):power=ms(mm(power,SD),-1);inv=ma(inv,power)
    assert mm(ma(identity,SD),inv)==identity
    Gd=mm(inv,S)
    md=[esum(mul(Gd[i][k],j[k])for k in range(M))for i in range(M)]
    exponent=plus(contact,scale(esum(eprod([j[i],Gd[i][k],j[k]])for i in range(M)for k in range(M)),F(-1,2)))
    R0=mul(scale(pf(AD),1/(a*b)),exp(exponent))
    dressed_mom=mul(pinv(pf(AD)),fermion(mul(exp(fD),subst(Um,[plus(x,m0)for x,m0 in zip(lam,md)],yy))))
    assert direct==mul(R0,dressed_mom)
    fixtures+=1

# Exact marked even-ring log and full leading inverse: all physical
# exterior coefficients, never independently project Q and reference.
logchecks=0
for _ in range(250):
    h={};u={};u0={}
    for m in range(2,1<<N,2):
        degree=m.bit_count()
        if rng.randrange(4):continue
        if degree%2==0:h[(m,0)]=rc()
        else:u[(m,0)]=rc();u0[(m,0)]=rc()
    q=plus(one,h);z=mul(gen(0),u);z0=mul(gen(0),u0)
    qtheta=plus(q,z)
    assert log(qtheta)==plus(log(q),mul(z,pinv(q)))
    assert mul(sub(one,z0),qtheta)==plus(q,sub(z,mul(z0,q)))
    logchecks+=1

# Complete weighted moment budget with no dependence on cube supremum;
# finite discrete proxy, also nonconstant outer coefficient factors.
momentchecks=cumulants=0
for _ in range(900):
    n=rng.randrange(2,8);d=rng.randrange(1,7)
    p=[F(rng.randrange(1,10))for i in range(n)];p=[x/sum(p)for x in p]
    y=[[rc()for j in range(d)]for i in range(n)]
    coeff=[rc()for j in range(d)];quadr=[[rc()for j in range(d)]for k in range(d)]
    ww=[rc()for i in range(n)]
    m=max(abs(x)for x in ww)
    C=max([F(1)]+[sum(p[i]*abs(y[i][j])for i in range(n))for j in range(d)]+
          [sum(p[i]*abs(y[i][j]*y[i][k])for i in range(n))for j in range(d)for k in range(d)])
    lhs=abs(sum(p[i]*ww[i]*(sum(coeff[j]*y[i][j]for j in range(d))+
                      sum(quadr[j][k]*y[i][j]*y[i][k]for j in range(d)for k in range(d)))for i in range(n)))
    assert lhs<=m*C*(sum(map(abs,coeff))+sum(abs(x)for row0 in quadr for x in row0))
    momentchecks+=1
    c0,c1,c2,p1,p2,p11,c01,c11,c02,c011=[rc()for i in range(10)]
    quot=(c2+c11+c02+c011/2)-(c1+c01)*p1+c0*(p1*p1-p2-p11/2)
    cum=c2+c11-c1*p1+c02-c0*p2+(c011-c0*p11-2*c01*p1+2*c0*p1*p1)/2
    assert quot==cum
    cumulants+=1
print("full nonlinear marked scalar/fermion completion",fixtures,"leading Q shifted moments",means)
print("exact shared-theta log/marked leading",logchecks,"complete moment budget",momentchecks,"marked second cumulants",cumulants)
