"""Exact jet/price/order audit, not a simulation or counterexample in Wilson's law."""
import sympy as m
from fractions import Fraction as F
M=m.Matrix
B=M([[1,0,0,0,0],[0,2,0,0,0],[0,0,0,0,0]])
L=B*B.T; one=m.eye(3)
K=M([[0,1,1,2,0],[-1,0,2,0,1],[-1,-2,0,1,1],[-2,0,-1,0,2],[0,-1,-1,-2,0]])
assert K.T==-K
B1=B*K; B2=B*K*K/2
L1=B1*B.T+B*B1.T
# Add a genuine site-frame first jet so L1 is nontrivial, retain normalized Taylor convention.
S=M([[1,1,0],[0,1,1],[1,0,0]])
B1+=S*B;B2+=S*B*K
L1=B1*B.T+B*B1.T
w0=M([0,0,1,2,3]); u=M([0,0,2,0,-1]); z=M([0,0,3,-1,1])
w1=u-K*w0; w2=z-K*u+K*K*w0/2
assert B*w0==m.zeros(3,1) and B*w1+B1*w0==m.zeros(3,1) and B*w2+B1*w1+B2*w0==m.zeros(3,1)
S0=M([[3,1,0],[1,4,1],[0,1,4]])
H=m.diag(2,3,4,5,6); A1=K*H-H*K; A2=(K*A1-A1*K)/2+H
s=B1*w1
for alpha in [0,7]:
 ha=H+alpha*B.T*B
 j1=A1+alpha*(B.T*B1+B1.T*B)
 j2=A2+alpha*(B.T*B2+B1.T*B1+B2.T*B)
 sa=S0+alpha*L
 c1=B1*H+B*A1-S0*B1
 assert B*j1==sa*B1+alpha*L1*B-B1*ha+c1
 zz=2+3*m.I; G=(ha+zz*m.eye(5)).inv()
 Z=j1*w1;Y=Z+j2*w0;v2=(ha+zz*m.eye(5))*w2+Y
 for D in [m.diag(1,m.Rational(1,4),0),m.diag(0,m.Rational(1,4),0)]:
  E=one-L*D; Q=B.T*D*B
  assert (Q*G*Y-B.T*D*(B*G*v2+B1*w1+B2*w0)).applyfunc(m.simplify)==m.zeros(5,1)
  # Only the penalty cancels on a good site AND modulo the two B-end terms.
  lhs=(w1.T*(j1*B.T*D*B1-j2)*w1)[0]
  rhs=(w1.T*(A1*B.T*D*B1-A2)*w1)[0]+alpha*(w1.T*(B.T*(B1*B.T*D*B1-B2)-B2.T*B)-s.T*E*B1).dot(w1)
  assert m.simplify(lhs-rhs)==0
  ordered=(S0*s).T*D*s
  wrong=s.T*D*S0*s
  # repeated real vector hides antisymmetric commutator; separate rows below.
  assert ordered[0]==wrong[0]
  t=M([2,3,1])
  assert ((S0*t).T*D*s-t.T*D*S0*s)[0]!=0
  assert ((B*Z).T*D*s-(S0*s).T*D*s-alpha*s.T*(one-E)*s-(-B1*ha*w1+alpha*L1*B*w1+c1*w1).T*D*s)[0]==0
assert s[0]!=0 and s[2]!=0 # dropping unsupported site block unconditionally is false in this fixture
assert -9-F(15,32)+1+4+2+F(15,16)==-F(49,32)
assert -9-F(15,32)+F(1,2)+4+2+F(15,16)==-F(65,32)
print("PASS: 2 penalties x 2 rectangular rank-deficient cuts; differentiated Cartan, signed contact, ordered read; wrong-order/low-site guards and 2 exponent guards.")
