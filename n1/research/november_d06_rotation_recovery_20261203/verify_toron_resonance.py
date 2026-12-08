"""Exact AP flat toron and scalar blocking resonance controls."""
from itertools import product, permutations
from fractions import Fraction as F
from random import Random
from sympy import (expand, Matrix, eye, zeros, I, diag, kronecker_product as kron,
                   Rational as R)

counts=dict(adjoint=0,links=0,rows=0,paths=0,parallel=0,
            projection=0,negative=0,dispersion=0,resonance=0,
            crossing=0,crossing_exact=0,supnorm=0)
sig=[Matrix([[0,1],[1,0]]),Matrix([[0,-I],[I,0]]),diag(1,-1)]
g=I*sig[2]
assert g*g.conjugate().T==eye(2) and g.det()==1
ad=[1 if g*s*g.conjugate().T==s else -1 for s in sig]
assert ad==[-1,-1,1]
for s,a in zip(sig,ad):
    assert g*s*g.conjugate().T==a*s
    counts['adjoint']+=1
# Temporal AP is one extra scalar -1; first two adjoint channels become periodic.
eff=[-a for a in ad]; assert eff==[1,1,-1]

def step(x,d,sign,N,col):
    y=list(x)
    cross=not(0<=y[d]+sign<N[d]); y[d]=(y[d]+sign)%N[d]
    return tuple(y), eff[col] if (d==3 and cross) else 1

for b in (3,9):
    N=(b,b,b,2*b)
    sites=list(product(*map(range,N)))
    # Signed transports and two covariantly parallel color sections.
    for x in sites:
        for mu,sgn in product(range(4),(-1,1)):
            for col in range(3):
                y,a=step(x,mu,sgn,N,col)
                xx,c=step(y,mu,-sgn,N,col)
                assert xx==x and a*c==1
                if col<2:
                    assert a==1
                    counts['parallel']+=1
                elif a==-1:
                    counts['negative']+=1
                counts['links']+=1
    # Test aligned and seam-crossing adjacent B-cell tilings. Raw signed
    # path transports are monomial, and flatness gives path independence.
    # Q row weight = b^-2.  Descending per-site check is exact, no floats.
    for phase in (0,1):
        seen=set()
        for j in range(2):
            x0=(0,0,0,(phase+j*b)%N[3])
            vals={}
            sums=[F(0),F(0),F(0)]
            for offset in product(range(b),repeat=4):
                x=tuple((x0[i]+offset[i])%N[i] for i in range(4))
                assert x not in seen
                seen.add(x)
                row=[1,1,1]
                for col in range(3):
                    # Endpoint color transport, all monotone paths have
                    # same only seam crossing parity.
                    row[col]=eff[col] if x0[3]+offset[3]>=N[3] else 1
                    # Count literal ordered path for each spatial/time ordering.
                    for order in ((0,1,2,3),(3,2,1,0)):
                        xx=x0; a=1
                        for d in order:
                            for _ in range(offset[d]):
                                xx,aa=step(xx,d,1,N,col); a*=aa
                        assert xx==x and a==row[col]
                        counts['paths']+=1
                    sums[col]+=F(row[col],b*b)
                vals[x]=row
            for col in range(3):
                assert sum(F(v[col]**2,b**4) for v in vals.values())==1
                counts['rows']+=1
            for col in (0,1):
                # Q_B maps constant 1 section to b^2, Q_B^T returns it.
                assert sums[col]==b*b
                for x,v in vals.items():
                    assert F(v[col],b*b)*sums[col]==1
                    counts['projection']+=1
        assert seen==set(sites)
# Exact Clifford Hermiticity and dispersion. Rational points on the circle
# check the polynomial formula; p=0 is an actual legal mode in colors 0,1.
gam=[kron(sig[0],s) for s in sig]+[kron(sig[1],eye(2))]
for i in range(4):
    assert gam[i].conjugate().T==gam[i]
    for j in range(4):
        assert gam[i]*gam[j]+gam[j]*gam[i]==(2*eye(4) if i==j else zeros(4))
def scalar(x):
    return R(x.numerator,x.denominator)
def c(b): return (1-F(1,b))/2
def t(b,u): return F(b-1,2)*u
def mean(b,u): return -b*u/(1-t(b,u))

rng=Random(812026)
for j in range(1,10):
    B=3**j; m=-F(2,B-1); b=B//3
    assert -1<=m<0 and m+1/(B*c(B))==0
    assert 1+b*c(b)*m==F(2*b,3*b-1)
    assert mean(b,-m)==-1
    for k in range(j):
        a=3**k
        assert 1+a*c(a)*m==F(B-a,B-1)>0
    counts['resonance']+=1
    for _ in range(14):
        r=[F(rng.randrange(-9,10),rng.randrange(1,10)) for i in range(4)]
        cv=[(1-x*x)/(1+x*x) for x in r]
        sv=[2*x/(1+x*x) for x in r]
        u=[1-x for x in cv]
        D=scalar(m+sum(u))*eye(4)
        for i in range(4):
            D+=I*scalar(sv[i])*gam[i]
        sq=(m+sum(u))**2+sum(s*s for s in sv)
        assert sq==m*m+2*(1+m)*sum(u)+2*sum(u[i]*u[k] for i in range(4) for k in range(i))
        assert (D.conjugate().T*D-scalar(sq)*eye(4)).applyfunc(expand)==zeros(4)
        assert sq>=m*m>0
        counts['dispersion']+=1
# First ternary crossing for every rational mass in roster incl exact resonances.
vals={F(a,b) for b in range(2,81) for a in range(1,b)}
vals.update(F(2,3**j-1) for j in range(2,20))
for u in sorted(vals):
    B=1
    while t(B,u)<1:
        B*=3
    assert B>1 and t(B//3,u)<1
    tb=t(B,u)
    assert tb==3*t(B//3,u)+u and tb<3+u
    assert 1+B*c(B)*(-u)==1-tb
    counts['crossing']+=1
    if tb==1:
        assert -u+1/(B*c(B))==0
        counts['crossing_exact']+=1
    else:
        assert tb>1 and mean(B,u)==(2*tb+u)/(tb-1)>3
        counts['supnorm']+=1
print("PASS exact AP toron, Wilson symbol and first ternary crossing:",counts)

# Root: exact original compact SU(2) clovers and covariant product difference
# in a small periodic four-dimensional noncommuting rational gauge fixture.
from fractions import Fraction as Fr
from itertools import product as itprod
from random import Random as Rng
q0=(Fr(1),Fr(0),Fr(0),Fr(0))
Qlist=[q0, (Fr(0),Fr(1),Fr(0),Fr(0)), (Fr(0),Fr(0),Fr(1),Fr(0)),
       (Fr(0),Fr(0),Fr(0),Fr(1)), (Fr(1,2),)*4,
       (Fr(1,2),Fr(-1,2),Fr(1,2),Fr(-1,2))]
def qm(a,b):
    w,x,y,z=a; s,t,u,v=b
    return (w*s-x*t-y*u-z*v, w*t+x*s+y*v-z*u,
            w*u-x*v+y*s+z*t, w*v+x*u-y*t+z*s)
def qi(a): return (a[0],-a[1],-a[2],-a[3])
def dv(a,b): return tuple(x-y for x,y in zip(a,b))
def vdot(a,b): return sum(x*y for x,y in zip(a,b))
def adv(a,v):
    return qm(qm(a,(Fr(0),*v)),qi(a))[1:]
N=3
sites=list(itprod(range(N),repeat=4))
def shift(x,d,k=1):
    y=list(x); y[d]=(y[d]+k)%N
    return tuple(y)
rng=Rng(8112)
U={(x,mu):rng.choice(Qlist) for x in sites for mu in range(4)}
assert all(qm(v,qi(v))==q0 for v in U.values())
def path(x,steps):
    out=q0
    for d,s in steps:
        if s==1: out=qm(out,U[x,d]); x=shift(x,d)
        else: x=shift(x,d,-1); out=qm(out,qi(U[x,d]))
    return out
F={}
for x in sites:
    for mu in range(4):
        for nu in range(4):
            if mu==nu: F[x,mu,nu]=(Fr(0),)*3; continue
            seqs=[[(mu,1),(nu,1),(mu,-1),(nu,-1)],
                  [(nu,1),(mu,-1),(nu,-1),(mu,1)],
                  [(mu,-1),(nu,-1),(mu,1),(nu,1)],
                  [(nu,-1),(mu,1),(nu,1),(mu,-1)]]
            # F components in generators with trace(T_a T_b)=-delta_ab/2.
            F[x,mu,nu]=tuple(sum(path(x,s)[j] for s in seqs)/2
                              for j in range(1,4))
for x in sites:
    for mu in range(4):
        for nu in range(4):
            assert F[x,mu,nu]==tuple(-q for q in F[x,nu,mu])
def df(x,d,mu,nu,sign):
    y=shift(x,d,sign)
    q=U[x,d] if sign==1 else qi(U[y,d])
    return dv(adv(q,F[y,mu,nu]),F[x,mu,nu])
def P(x,d,mu,rho,nu,sigma,sign):
    return vdot(df(x,d,mu,rho,sign),df(x,d,nu,sigma,sign))
B={}
count_s=dict(backward=0,divergence=0,sbp=0)
for x in sites:
    for mu in range(4):
        for nu in range(4):
            for rho in range(4):
                assert P(x,mu,mu,rho,nu,rho,-1)==P(shift(x,mu,-1),mu,mu,rho,nu,rho,1)
                count_s['backward']+=1
            B[x,mu,nu]=sum(P(x,mu,mu,rho,nu,rho,1) for rho in range(4))/2
            if mu==nu:
                for rho in range(4):
                    for sig in range(4):
                        assert P(x,nu,rho,sig,rho,sig,-1)==P(shift(x,nu,-1),nu,rho,sig,rho,sig,1)
                        count_s['backward']+=1
                B[x,mu,nu]-=sum(P(x,nu,rho,sig,rho,sig,1)
                                  for rho in range(4) for sig in range(4))/8
S={}
for x in sites:
    for nu in range(4):
        S[x,nu]=sum(P(x,mu,mu,rho,nu,rho,1)-P(x,mu,mu,rho,nu,rho,-1)
                     for mu in range(4) for rho in range(4))/2
        S[x,nu]-=sum(P(x,nu,rho,sig,rho,sig,1)-P(x,nu,rho,sig,rho,sig,-1)
                      for rho in range(4) for sig in range(4))/8
        assert S[x,nu]==sum(B[x,mu,nu]-B[shift(x,mu,-1),mu,nu] for mu in range(4))
        count_s['divergence']+=1
for _ in range(5):
    eps={x:rng.randrange(-9,10) for x in sites}
    for nu in range(4):
        assert sum(eps[x]*S[x,nu] for x in sites)==-sum(
            (eps[shift(x,mu)]-eps[x])*B[x,mu,nu]
            for x in sites for mu in range(4))
        count_s['sbp']+=1
witness=next((x,mu,nu,B[x,mu,nu],B[x,nu,mu])
             for x in sites for mu in range(4) for nu in range(mu+1,4)
             if B[x,mu,nu]!=B[x,nu,mu])
print("PASS original compact clover product divergence",count_s,"asymmetry witness",witness)
# The equivalent polarized stress formula, and literal total torque.
polarized=0
for x in sites:
    for mu in range(4):
        y=shift(x,mu)
        for nu in range(4):
            def site(z):
                v=sum(vdot(F[z,mu,rho],F[z,nu,rho]) for rho in range(4))
                if mu==nu:
                    v-=sum(vdot(F[z,rho,sig],F[z,rho,sig])
                           for rho in range(4) for sig in range(4))/4
                return v
            Tavg=(site(x)+site(y))/2
            correct=sum(vdot(F[x,mu,rho],adv(U[x,mu],F[y,nu,rho]))+
                        vdot(adv(U[x,mu],F[y,mu,rho]),F[x,nu,rho])
                        for rho in range(4))/2
            if mu==nu:
                correct-=sum(vdot(F[x,rho,sig],adv(U[x,mu],F[y,rho,sig]))
                             for rho in range(4) for sig in range(4))/4
            assert Tavg-B[x,mu,nu]==correct
            polarized+=1
totals={(mu,nu):sum(B[x,mu,nu]-B[x,nu,mu] for x in sites)
        for mu in range(4) for nu in range(mu+1,4)}
assert any(totals.values())
print("PASS polarized stress",polarized,"actual periodic torque totals",totals)
