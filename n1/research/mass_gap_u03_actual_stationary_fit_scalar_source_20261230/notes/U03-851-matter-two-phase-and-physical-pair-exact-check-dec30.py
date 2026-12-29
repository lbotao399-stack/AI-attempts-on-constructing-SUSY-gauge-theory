"""Finite checks of original Screening(4)-(5), Witness(21), no physical bound."""
import sympy as s
from itertools import product
I=s.I
z=s.zeros(2); one=s.eye(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.Matrix([[1,0],[0,-1]])]
def blk(a,b,c,d): return a.row_join(b).col_join(c.row_join(d))
gam=[blk(z,one,one,z)]+[blk(z,I*a,-I*a,z) for a in sig]
G5=blk(one,z,z,-one); P=(s.eye(4)+G5)/2; Q=s.eye(4)-P
J=I*sig[1]; C=blk(J,z,z,-J)
for a,b in product(range(4),repeat=2):
 assert s.simplify(gam[a]*gam[b]+gam[b]*gam[a]-2*int(a==b)*s.eye(4))==s.zeros(4)
for g in gam:
 assert (C*g).T==C*g and (G5*g+g*G5)==s.zeros(4)
D=[I*P*g for g in gam]
p,q=s.symbols('p q',real=True)
for a in range(4):
 V=2*p*P+q*D[a]*D[1].conjugate().T
 assert s.expand(s.trace(V*V.conjugate().T))==2*(4*p*p+q*q+4*int(a==1)*p*q)
r,p0,p1=s.symbols('r p0 p1',real=True,nonzero=True)
CA=8
B=lambda a: 2*CA*(4*p1**2+q**2+4*int(a==1)*p1*q)/(r**2*(r**2+2*(p1 if a==1 else p0)*q+q**2))
coeff=s.simplify((s.diff(B(0),q,2).subs(q,0)-s.diff(B(1),q,2).subs(q,0))/4)
expected=CA*(16*p1**2*p0**2/r**8-16*p1**4/r**8+8*p1**2/r**6)
assert s.simplify(coeff-expected)==0
mean=16*s.Rational(1,24)-16*s.Rational(1,8)+8*s.Rational(1,4)
assert mean==s.Rational(2,3)
assert s.simplify(2*s.pi**2/(2*s.pi)**4*CA*mean)==2/(3*s.pi**2)
# Original centered covariance G=(slash u) C^-1, common pi^-2 |u|^-4 omitted.
u=s.symbols('u0:4',real=True); u2=sum(x*x for x in u)
sl=sum((x*g for x,g in zip(u,gam)),s.zeros(4)); K=sl*C.inv(); assert K.T==K
# Direct ordered crossing Wick: -G_ac G_bd + G_ad G_bc, both bilinears have 1/2.
def wick(A,B):
 assert A.T==-A and B.T==-B
 direct=s.Rational(3,4)*sum(A[a,b]*B[c,d]*(-K[a,c]*K[b,d]+K[a,d]*K[b,c]) for a,b,c,d in product(range(4),repeat=4))
 val=s.expand(direct)
 assert s.expand(val-s.Rational(3,2)*s.trace(B*K.T*A*K))==0
 return val
assert s.expand(wick(C*P,C*Q)-3*u2)==0
assert wick(C*P,C*P)==0 and wick(C*Q,C*Q)==0
ax=[C*g*G5 for g in gam]
for a,b in product(range(4),repeat=2):
 assert s.expand(wick(ax[a],ax[b])-6*(2*u[a]*u[b]-int(a==b)*u2))==0
assert s.expand(sum(wick(ax[a],ax[a]) for a in range(4))+12*u2)==0
print('PASS original plus spin trace, two-phase angular coefficient 2/(3*pi^2), and all 16 axial + four chiral ordered Wick traces: M+M-=3u², axial trace=-12u², physical ratio -4*(3)/(-12)=1.')
print('Scope: exact finite trace identities in stated Clifford/charge conventions, no stationary or interacting bound.')
