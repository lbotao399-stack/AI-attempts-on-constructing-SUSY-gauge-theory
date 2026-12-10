#!/usr/bin/env python3
"""Exact rational geometry/sewing for R117 spatial E14 curvature. Finite only."""
from fractions import Fraction as Q
from itertools import product
import random
import sympy as sp

rng=random.Random(11704)
one=(Q(1),Q(0),Q(0),Q(0)); zero=(Q(0),)*4
def mul(a,b):
    s,x,y,z=a;t,u,v,w=b
    return (s*t-x*u-y*v-z*w,s*u+t*x+y*w-z*v,
            s*v+t*y+z*u-x*w,s*w+t*z+x*v-y*u)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(c,a):return tuple(c*x for x in a)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def dmul(a,b):
    x,dx=a;y,dy=b
    return mul(x,y),add(mul(dx,y),mul(x,dy))
def dinv(a):return inv(a[0]),inv(a[1]) # inversion of unit q = conjugation
units=[one,scale(-1,one),(Q(1,2),)*4]
units += [tuple(Q(3,5) if k==0 else Q(sign*4,5) if k==i else Q(0)
                for k in range(4)) for i in range(1,4) for sign in (-1,1)]
assert all(mul(a,inv(a))==one for a in units)
gens=[tuple(Q(1,2) if k==i else Q(0) for k in range(4)) for i in range(1,4)]
N=4
def shift(x,i,sgn):
    y=list(x);y[i]=(y[i]+sgn)%N;return tuple(y)
def link(U,x,i,mark,T):
    a=U[x,i];return a,mul(T,a) if (x,i)==mark else zero
def loop(U,x,steps,mark=None,T=zero):
    y=x;out=(one,zero)
    for i,sgn in steps:
        if sgn==1:
            out=dmul(out,link(U,y,i,mark,T));y=shift(y,i,1)
        else:
            y=shift(y,i,-1);out=dmul(out,dinv(link(U,y,i,mark,T)))
    assert y==x
    return out
def clover(U,x,nu,mu,mark=None,T=zero):
    steps=[(nu,1),(mu,1),(nu,-1),(mu,-1)]
    u=du=zero
    for k in range(4):
        q,dq=loop(U,x,steps[k:]+steps[:k],mark,T)
        u=add(u,scale(Q(1,8),add(q,scale(-1,inv(q)))))
        du=add(du,scale(Q(1,8),add(dq,scale(-1,inv(dq)))))
    return u,du
def xi(U,x,mu,nu,mark=None,T=zero):
    y=shift(x,mu,1);a=clover(U,x,nu,mu,mark,T)
    b=clover(U,y,nu,mu,mark,T);u=link(U,x,mu,mark,T)
    ub=dmul(dmul(u,b),dinv(u))
    return add(a[0],scale(-1,ub[0])),add(a[1],scale(-1,ub[1]))
def plaquettes(U,mark,T,spatial_only=False):
    # Native clock 0; two transverse directions 1,2 used for this local identity.
    result=Q(0)
    for x in product(range(N),repeat=3):
        for i,j in [(0,1),(0,2),(1,2)]:
            if spatial_only and i==0:continue
            _,dq=loop(U,x,[(i,1),(j,1),(i,-1),(j,-1)],mark,T)
            result+=dq[0]
    return result

geocount=0
for seed in range(3):
    U={(x,i):(one if i==0 else rng.choice(units))
       for x in product(range(N),repeat=3) for i in range(3)}
    xs=[(rng.randrange(N),rng.randrange(N),rng.randrange(N)) for _ in range(6)]
    for x,mu in product(xs,(1,2)):
        nu=3-mu;e=(x,mu)
        z,_=xi(U,x,mu,nu)
        assert z[0]==0
        div=Q(0)
        for a,T in enumerate(gens,1):
            _,dz=xi(U,x,mu,nu,e,T)
            div+=2*dz[a]
        assert div==0
        g=U[shift(x,0,-1),mu];h=U[x,mu];p=U[shift(x,0,1),mu]
        # Independently differentiate all original positive Wilson plaquettes.
        spatial=plaquettes(U,e,z,True);full=plaquettes(U,e,z,False)
        # Temporal gauge kernel derivative at current h, later on previous cut,
        # earlier on next cut. beta multiplies all, irrelevant exact coefficient.
        dprev=mul(mul(z,h),inv(g))[0]
        dnext=-mul(mul(p,inv(h)),z)[0]
        assert full-spatial==dprev+dnext
        # Check each cut's common-left invariance: earlier and later
        # derivatives are exact opposites for the central convolution.
        for T in gens:
            left=-mul(mul(h,inv(g)),T)[0]
            right=mul(mul(T,h),inv(g))[0]
            assert left+right==0
        geocount+=5

# Finite ordered noncommuting analogues, exact rational arithmetic. Gauge
# derivative D is skew; multiplier M and scalar g commute with C, not D.
R=sp.Rational
Id=sp.eye
kron=sp.kronecker_product
count=0
for seed in range(12):
    rng=random.Random(seed+117)
    d=3; nf=2
    D0=sp.Matrix(d,d,lambda i,j: rng.randrange(-2,3));D0=D0-D0.T
    D=kron(D0,Id(nf));K=kron(Id(d)-D0*D0,Id(nf))
    assert D*K==K*D and D.T==-D
    M=kron(sp.diag(*(rng.randrange(-3,4) for _ in range(d))),Id(nf))
    g=kron(sp.diag(*(rng.randrange(-3,4) for _ in range(d))),Id(nf))
    Js=[]
    for i in range(d):
        Js.append(sp.Matrix([[i+1,0],[R(rng.randrange(-3,4),5),i+2]]))
    J=sp.diag(*Js);C=J*J.T
    assert M*C==C*M and g*C==C*g
    V=(D*M-g/2)/4
    actual=-((-K*D)*M*C*K+K*M*C*(D*K)+K*g*C*K)/4
    S=V*C+C*V.T
    assert actual==K*S*K and S==S.T
    count+=2
    # Explicit same-sign error countercontrol; generically not the true mark.
    wrong=(-K*D*M*C*K-K*M*C*D*K-K*g*C*K)/4
    if D*M*C!=0:
        assert wrong!=actual
        count+=1

# Two disjoint raw gauge anchors, arbitrary shared C (not product of site
# Gaussian weights). Their lower, upper and scalar contributions reproduce
# the full four placements after independent literal kernel differentiation.
for seed in range(8):
    rng=random.Random(88+seed)
    nx=ny=2;nf=2
    d=sp.Matrix([[0,1],[-1,0]]);i2=Id(2)
    Dx=kron(d,i2,i2);Dy=kron(i2,d,i2)
    Mx=kron(sp.diag(1,2),i2,i2);My=kron(i2,sp.diag(-1,2),i2)
    gx=kron(sp.diag(-2,4),i2,i2);gy=kron(i2,sp.diag(1,-3),i2)
    J=sp.diag(*(sp.Matrix([[i+1,0],[R(rng.randrange(-3,4),7),i+2]]) for i in range(4)))
    C=J*J.T;Ji=J.inv()
    Vx=(Dx*Mx-gx/2)/4;Vy=(Dy*My-gy/2)/4
    assert Vx*Vy==Vy*Vx and Vx.T*Vy.T==Vy.T*Vx.T
    def choices(D,M,g):
        # left/right pairs, coefficients for the literal lower/upper/scalar
        return [(D*M/4,Id(8)),(Id(8),-M*D/4),(-g/4,Id(8))]
    literal=sp.zeros(8)
    for (Lx,Rx),(Ly,Ry) in product(choices(Dx,Mx,gx),choices(Dy,My,gy)):
        literal+=Lx*Ly*C*Ry*Rx
    four=Vx*Vy*C+Vx*C*Vy.T+Vy*C*Vx.T+C*Vy.T*Vx.T
    # Symmetric splitting of the real scalar is equivalent at disjoint anchor
    # because each g commutes with C and other's raw operators.
    assert literal==four
    ax=Ji*Vx*J;ay=Ji*Vy*J;hx=ax+ax.T;hy=ay+ay.T
    relative=Ji*literal*Ji.T
    assert relative-hx*hy==ay*ax.T-ax.T*ay
    count+=3
    # Another actual same-site source density; compare simultaneous placement.
    Y=kron(i2,sp.Matrix([[2,1],[1,3]]),i2)*C
    hY=Ji*Y*Ji.T
    joint=Vx*Y+Y*Vx.T
    assert Ji*joint*Ji.T-hY*hx==ax*hY-hY*ax
    count+=1

print("R117 spatial curvature exact checks passed:",geocount,
      "native rational geometry/divergence/direction controls,",count,"ordered finite sewing/contact controls.")
