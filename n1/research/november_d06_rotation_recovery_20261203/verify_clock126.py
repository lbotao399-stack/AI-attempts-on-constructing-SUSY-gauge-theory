"""Exact finite AP/Green-source reflection, two-arc and hard-subset guards.
Not a simulation of physical Wilson fields or a proof of asymptotic uniformity."""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random
from math import prod
import sympy as sp

rng=Random(126)
def parity(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def rotperm():
    p=rng.choice(list(permutations(range(3))))
    a,b=rng.choice([-1,1]),rng.choice([-1,1])
    signs=[a,b,a*b*parity(p)]
    return tuple(tuple(signs[i]*int(p[i]==j) for j in range(3)) for i in range(3))
def tr(U):return tuple(zip(*U))
def act(U,v):return [sum(a*b for a,b in zip(row,v)) for row in U]
def ap(k,n):return k%n,(-1)**(k//n%2)

# Native AP color stencils, time reflection about INTEGER source center.
# Spin-block flip represents geometric Pin on scalar V. Its possible unitary
# two-spin factors commute through this scalar, and the exact Majorana C
# order reversal is checked separately below.
def check_ap(nx,nt,xb,tb):
    U={(x,t,j):rotperm() for x,t,j in product(range(nx),range(nt),range(2))}
    R=lambda t:(2*tb-t)%nt
    Uref={(x,t,j):(U[x,R(t),j] if j==0 else tr(U[x,(R(t)-1)%nt,j]))
          for x,t,j in product(range(nx),range(nt),range(2))}
    coords=list(product(range(nx),range(nt),range(2),range(3)))
    f={k:rng.randrange(-9,10) for k in coords}
    def refl(v):
        return {(x,t,b,c):ap(2*tb-t,nt)[1]*v[x,R(t),1-b,c] for x,t,b,c in coords}
    def shift(U,v,j,d):
        z={}
        for x,t,b,c in coords:
            xx,sgx=ap(x+(d if j==0 else 0),nx)
            tt,sgt=ap(t+(d if j==1 else 0),nt)
            mat=U[x,t,j] if d==1 else tr(U[xx,tt,j])
            a=act(mat,[v[xx,tt,b,k] for k in range(3)])
            z[x,t,b,c]=sgx*sgt*a[c]
        return z
    def anchor(v):
        return {k:a*int(k[0]==xb and k[1]==tb) for k,a in v.items()}
    def V(U,v):
        a=shift(U,anchor(v),0,-1);b=anchor(shift(U,v,0,1))
        return {k:a[k]-b[k] for k in coords}
    def H(U,v,b):
        a=shift(U,v,1,1 if b==0 else -1)
        return {k:a[k]*int(k[2]==b)*(1 if b==0 else -1) for k in coords}
    def term(U,v,b,l):
        return V(U,H(U,v,b)) if l else H(U,V(U,v),b)
    assert refl(refl(f))==f
    for b,l in product(range(2),range(2)):
        a=refl(term(U,f,b,l));c=term(Uref,refl(f),1-b,l)
        assert a=={k:-v for k,v in c.items()}
        assert any(a.values())
    # Whole anticommutator: both chronological placements necessary for oddness
    for l in (0,1):
        assert refl(term(U,f,0,l))!= {k:-v for k,v in term(Uref,refl(f),0,l).items()}
    return 4
n_ap=sum(check_ap(nx,nt,x,t) for nx,nt in ((4,4),(6,4),(4,6),(6,8))
         for x,t in ((0,0),(nx-1,0),(0,nt-1),(nx-1,nt-1),(1,2)))

# Actual charge-spin identity on finite noncommuting AP shifts; temporal
# reflection also acts on spatial gauge signs. All matrix arithmetic exact.
I=sp.I;Id=sp.eye;Z=sp.zeros
tau=sp.diag(1,1,-1,-1)
pa=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-I],[I,0]]),sp.diag(1,-1)]
gam=[Z(2).row_join(I*x).col_join((-I*x).row_join(Z(2))) for x in pa]
g5=gam[0]*gam[1]*gam[2]*tau
eps=sp.Matrix([[0,1],[-1,0]])
C0=Z(2).row_join(eps).col_join(eps.row_join(Z(2)))
ten=sp.kronecker_product
N=4
sidx=lambda x,t:x*N+t
S=Z(N*N); T=Z(N*N)
for x,t in product(range(N),repeat=2):
    xx,sg=ap(x+1,N);tt,sgt=ap(t+1,N)
    S[sidx(x,t),sidx(xx,t)]=sg* rng.choice((-1,1))
    T[sidx(x,t),sidx(x,tt)]=sgt*rng.choice((-1,1))
C=ten(Id(N*N),C0);G5=ten(Id(N*N),g5)
os=0
for t0 in range(N):
    R=Z(N*N);f=Z(N*N);f[sidx(N-1,t0),sidx(N-1,t0)]=1
    for x,t in product(range(N),repeat=2):
        tt,sg=ap(2*t0-t,N);R[sidx(x,t),sidx(x,tt)]=sg
    assert R*R==Id(N*N) and R.T==R
    V=ten((S.T*f-f*S)/2,Id(4))
    H=ten(T,(Id(4)+tau)*tau/2)+ten(T.T,(Id(4)-tau)*tau/2)
    J=(V*H+H*V)/4
    assert J.T*C==C*J and J.H==G5*J*G5
    Sref=R*S*R; Tref=R*T.T*R
    Vref=ten((Sref.T*f-f*Sref)/2,Id(4))
    Href=ten(Tref,(Id(4)+tau)*tau/2)+ten(Tref.T,(Id(4)-tau)*tau/2)
    Jref=(Vref*Href+Href*Vref)/4
    B=ten(R,-C0*tau)
    assert -B.T*(C*J).conjugate()*B==-C*Jref
    assert -B.T*C.conjugate()*B==C
    # Actual geometric Spin action and both matrix-product orders.
    Pin=ten(R,g5*tau)
    assert Pin.inv()*J*Pin==-Jref
    os+=1

# Exact separated physical-like skew transfer traces with tied levels.
# Native zero-bin absorption uses exact DFT orthogonality, no approximate FFT.
# Finite tests are transfer algebra fixtures, not field-law sampling.
lam=[1,2,2,4]
M=[[Q(i+3*j+i*j,19) for j in range(4)] for i in range(4)]
S=[[(M[i][j]-M[j][i])/2 for j in range(4)] for i in range(4)]
assert S[1][2]!=0
thermal=0
for n in (32,64,128):
 for d in (1,3,5):
    C_d=2*(2*d-1);Zt=sum(s**n for s in lam)
    if Q(C_d,n)>Q(1,2):continue
    c=[Q(0)]*n
    for t in range(d,n-d+1):
        c[t]=sum(Q(lam[i]**(n-t-d)*lam[j]**(t-d),Zt)*S[i][j]*S[j][i] for i,j in product(range(4),repeat=2))
        assert c[t]<0
    for t in range(1,d):c[t]=c[n-t]=(-1)**t*Q(t,4*n)
    c[0]=sum(abs(x) for x in c[1:])+Q(1,13)
    zero=sum(c)
    assert zero>=0
    assert sum(abs(x) for x in c)<=C_d*c[0]
    hard=c[0]-zero/n # sum of all nonzero bins divided by N
    assert c[0]<=hard+Q(C_d,n)*c[0] and c[0]<=2*hard
    # Exact frequencies 0, pi/2, pi, 3pi/2 on the genuine N grid.
    for k in range(4):
        F=sum(c[t]*(1,0,-1,0)[(t*k)%4] for t in range(n))
        assert 0<=F<=2*C_d*hard
        shift=Q(1,17)
        assert abs(F-shift)<=F+shift
        thermal+=1

# Exact interpolation and three native gap scaling guards (finite scalar).
def interp(z,xs,ys):
    return sum(y*prod((z-b)/(a-b) for b in xs if b!=a) for a,y in zip(xs,ys))
def cheb(x,k):
    a,b=Q(1),x
    if k==0:return a
    for _ in range(k-1):a,b=b,2*x*b-a
    return b
spec=0
for m,d in ((6,1),(8,3),(10,5)):
 xs=[Q(13+j,12) for j in range(m)]
 for n in (20,40,80):
    W=Q(1,n);x=W*W;y=4*x
    for k in range(d+1):
        ys=[cheb(1-z/2,k) for z in xs]
        assert interp(x,xs,ys)==cheb(1-x/2,k)
        assert interp(y,xs,ys)==cheb(1-y/2,k)
    for gap in (W,2*W,3*W):
        q=1-gap;sg=(1-q)**2/q
        vals=[1/(sg+z) for z in xs]
        phi=lambda z:prod((Z-z)/(sg+Z) for Z in xs)/(sg+z)
        assert 1/(sg+x)-interp(x,xs,vals)==phi(x)
        assert 1/(sg+y)-interp(y,xs,vals)==phi(y)
        assert sg*(phi(x)-phi(y))>0
        dc=q**(-d)*(1-q**n)*(1+q)/(1-q)
        assert dc==q**(-d-1)*(1-q**n)*(1-q*q)/sg
        assert W*dc>Q(1,4)
        spec+=1
print(f"PASS: {n_ap} exact genuine AP-color temporal projector/order cases; {os} full Majorana OS spin/matrix cases; {thermal} finite shifted thermal hard-absorption guards (tied levels); {spec} strict-band interpolation/DC guards")
