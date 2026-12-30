"""Exact independent algebra checks for native #946 bosonic reader.
No gauge integration, contact matching or continuum estimates.
"""
import sympy as s
from itertools import product
I=s.I
E=s.Matrix([[0,1],[-1,0]])
C=s.diag(-E,E)
eps=C.inv()
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
zero=s.zeros(2)
def block(a,b,c,d):return a.row_join(b).col_join(c.row_join(d))
gam=[block(zero,-I*x,I*x,zero) for x in sig]+[block(zero,s.eye(2),s.eye(2),zero)]
t=[g*eps for g in gam]
n=0
def eq(a,b):
    global n
    n+=1
    if isinstance(a,s.MatrixBase) or isinstance(b,s.MatrixBase):
        assert a.shape==b.shape
        assert all(s.simplify(x)==0 for x in a-b),(a,b)
    else: assert s.simplify(a-b)==0,(a,b)
for mu,nu in product(range(4),repeat=2):eq(gam[mu]*gam[nu]+gam[nu]*gam[mu],2*int(mu==nu)*s.eye(4))
for mu in range(4):
    eq(gam[mu].T,-C*gam[mu]*eps)
    eq(t[mu].T,t[mu])
for a,b,g,h in product(range(2),repeat=4):
    eq(sum(x[a,2+g]*x[b,2+h] for x in t),-2*eps[a,b]*eps[2+g,2+h])
# Unrestricted dotted polarization, including off-diagonal cross terms.
d=s.Matrix(s.symbols("d0 d1"))
pol=lambda M,a: (M[a,2:4]*d)[0]
for lam,c in product(range(4),range(2)):
    lhs=-sum(pol(t[mu],1)*((gam[mu]*gam[lam]-gam[lam]*gam[mu])/4)[0,c] for mu in range(4))
    rhs=pol(t[lam],0)*int(c==1)-pol(t[lam],1)*s.Rational(1,2)*int(c==0)
    eq(lhs,rhs)
# Flattened spin-vector inverse used to reconstruct symmetric native Theta.
TT=s.Matrix(4,4,lambda j,mu:t[mu][j//2,2+j%2])
Em=s.kronecker_product(eps[:2,:2],eps[2:,2:])
eq(TT*TT.T,-2*Em)
eq(-s.Rational(1,2)*TT.T*Em.inv()*TT,s.eye(4))
p=s.Matrix(s.symbols("p0:4",real=True))
p2=(p.T*p)[0]
tp=sum((p[mu]*t[mu] for mu in range(4)),s.zeros(4))
eq(tp*C*tp.T,p2*eps)
epdot=eps[2:,2:]
raised=epdot.inv()
dpol=raised*tp[1,2:4].T
eq((tp[1,2:4]*dpol)[0],0)
eq((tp[0,2:4]*dpol)[0],p2)
# D_d for arbitrary d and longitudinal/transverse scalar coefficients.
PiT,PiL=s.symbols("PiT PiL")
CR=PiT*(s.eye(4)-p*p.T/p2)+PiL*p*p.T/p2
pplus=tp[0,2:4].T
left=s.Matrix([sum(raised[g,h]*pplus[h]*t[mu][0,2+g] for g,h in product(range(2),repeat=2)) for mu in range(4)])
right=s.Matrix([pol(t[nu],1) for nu in range(4)])
D=(I*left.T*CR*right)[0]
eq(D,2*I*pol(tp,0)*PiT)
poly=(p2*(p2*s.eye(4)-p*p.T))
eq(s.trace(poly*CR),3*p2**2*PiT)
kap=s.symbols("kappa")
# Odd K relation u M = (-ip)(-3v D), kappa=4v/u.
M=3*I*pol(tp,0)*kap*D/4
eq(M,-s.Rational(3,2)*kap*pol(tp,0)**2*PiT)
eq(M.subs(dict(zip(d,dpol)), simultaneous=True),-kap*s.trace(poly*CR)/2)
# Exact position-space derivative operator on the free current tensor.
x=s.Matrix(s.symbols("x0:4",real=True))
r2=(x.T*x)[0]
c=s.symbols("c")
R=c*(s.eye(4)-2*x*x.T/r2)/r2**3
for mu in range(4):eq(sum(s.diff(R[mu,nu],x[nu]) for nu in range(4)),0)
trace=s.trace(R)
lap=lambda f:sum(s.diff(f,z,2) for z in x)
eq(lap(lap(trace)),2304*c/r2**5)
print(f"PASS {n} exact symbolic identities in native Clifford/Fourier conventions")
