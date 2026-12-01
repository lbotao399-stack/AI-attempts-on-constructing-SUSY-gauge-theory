"""Exact Wilson center-conditioned opposite numerator signs at N=36."""
from fractions import Fraction as Q
from itertools import product
import sympy as S

N=36
t=12
b=Q(2591,2592)
# Electric phase z=(60+11i)/61, magnetic phase exp(2pi i/36).
# 1/6 <= sin(pi/18) <= 1/5: pi>31/10, pi<22/7 and
# sin(x)>=x-x^3/6, sin(x)<=x. cos >=1-x^2/2>7/8.
xlo=Q(31,180)
xhi=Q(11,63)
se=Q(11,61)
assert xlo-xhi**3/6>Q(1,6) and xhi<Q(1,5)
assert 1-xhi**2/2>Q(7,8) and Q(60,61)>Q(7,8)
rlo,rhi=Q(3,4),Q(5,4)
assert (Q(1,6)/se)**2>rlo and (Q(1,5)/se)**2<rhi
rho=Q(6,N**3)
bad=rho**2/(2*(1-rho))
e=4*N*(1+rhi)*bad
assert e<Q(1,300000)

P1=S.Matrix([[0,1],[1,0]])
P2=S.Matrix([[0,-S.I],[S.I,0]])
P3=S.diag(1,-1)
e4=S.eye(4)
G=[S.kronecker_product(P3,S.eye(2))]+[S.kronecker_product(P1,M) for M in (P1,P2,P3)]
C=G[2]
E=G[0]*G[2]
B=G[2]*G[3]
a,z=S.symbols("forward backward",real=True)
K=(a*(e4+G[0])-z*(e4-G[0]))/2
def rows(J,L):
    V=J*K*C.inv()*L.T
    return tuple(S.expand(S.trace(H*V)) for H in (C,C*G[0]))
assert rows(E,E)==(2*a-2*z,-2*a-2*z)
assert rows(B,B)==(2*a-2*z, 2*a+2*z)
assert rows(E,B)==rows(B,E)==(0,0)
assert S.trace(E.H*B)==0

def auto(p,l):
    s=[1 if j%p<p//2 else -1 for j in range(N)]
    y=[Q(s[j]+s[j-1],2) for j in range(N)]
    return sum(y[j]*y[(j+l)%N] for j in range(N))/N

def terms(period,r):
    ee={}; chi={}
    for l in range(t-1,t+2):
        a=b**(N-l-1)/(1+b**N)
        z=b**(l-1)/(1+b**N)
        f=2*(a-z); h=2*(a+z)
        A=auto(period,l)
        ee[l]=(A*f,-A*h)
        chi[l]=((A+r)*f,(-A+r)*h)
    D=lambda ys,i:(ys[t+1][i]-ys[t-1][i])/2
    return -D(chi,1),D(chi,0),D(ee,0),D(ee,1)

def prove(period,sign):
    data=[terms(period,r) for r in (rlo,rhi)]
    assert data[0][2:]==data[1][2:]
    v=lambda a:a[0]*a[2]+a[1]*a[3]
    # Both linear trial products separately integrate each signed row.
    ideal=min(sign*v(a) for a in data)
    err=(sum(max(abs(a[k]) for a in data) for k in range(4)))*e+2*e**2
    assert ideal-err > Q(1,10000)
    return ">1/10000"

if __name__=="__main__":
    assert [auto(18,l) for l in (11,12,13)]==[Q(-5,9),Q(-1,3),Q(-1,9)]
    assert [auto(36,l) for l in (11,12,13)]==[Q(-2,9),Q(-1,3),Q(-4,9)]
    print("complete center-conditioned signs: period18 negative",prove(18,-1),
          "period36 positive",prove(36,1), "in sin(theta)^4 units")
