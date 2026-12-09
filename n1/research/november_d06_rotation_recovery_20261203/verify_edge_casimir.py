"""Exact SU(2)-adjoint left rotations on a forward/backward Wilson hop.
The polynomial F fixture checks chain signs; it is not an ensemble estimate.
"""
import sympy as sp
I=sp.eye(3)
L=[sp.Matrix(m) for m in (((0,0,0),(0,0,-1),(0,1,0)),((0,0,1),(0,0,0),(-1,0,0)),((0,-1,0),(1,0,0),(0,0,0)))]
assert sum((l*l for l in L),sp.zeros(3))==-2*I
P=sp.diag(0,0,1,1); Q=sp.eye(4)-P
A=sp.Rational(27,7)
for a,vec in [(1,(2,2,2)),(1,(2,-3,5)),(3,(4,0,-1))]:
 v=sp.Matrix(vec); vv=v.dot(v); cross=sum((v[i]*L[i] for i in range(3)),sp.zeros(3))
 R=((a*a-vv)*I+2*v*v.T+2*a*cross)/(a*a+vv)
 assert R.T*R==I and R.det()==1
 for seam in [1,-1]:
  def H(B):return seam*sp.BlockMatrix([[sp.zeros(12),sp.kronecker_product(P,B)],[sp.kronecker_product(Q,B.T),sp.zeros(12)]]).as_explicit()
  H0=H(R); D=A*sp.eye(24)-H0
  hj=[H(l*R) for l in L]; h2=[H(l*l*R) for l in L]
  assert sum(h2,sp.zeros(24))==-2*H0
  V=sp.Matrix(24,24,lambda i,j: (3*i+7*j+i*j)%11-5);W=sp.Matrix(24,24,lambda i,j:(i*i+3*j*j+i*j+1)%13-6)
  def coords(M):return (sum(V.multiply_elementwise(M)),sum(W.multiply_elementwise(M)))
  def f(M):
   s,t=coords(M);return s*s*t+s*t*t+3*s*s-7*t
  x,y=sp.symbols('x y',real=True)
  def fr(J):return sp.diff(f(D+x*J),x).subs(x,0)
  b=fr(H0)
  beta=sp.Rational(25,9); gaugegrad=[sp.Rational(2,11),sp.Rational(4,3),sp.Rational(-7,9)]
  Score=0; Force=0
  for J,J2,E in zip(hj,h2,gaugegrad):
   current=fr(J); logjac=sp.diff(f(D+x*J),x,2).subs(x,0)
   # True link left rotation curve to second jet and corresponding rotated tangent:
   # represent j(U(t)) via independent additive y before extracting the x derivative.
   J_path=J+x*J2
   D_path=D-x*J-x*x*J2/2
   p,q=coords(D_path+y*J_path)
   vj=sp.diff(p*p*q+p*q*q+3*p*p-7*q,x,y).subs({x:0,y:0})
   dF=sp.diff(f(D_path),x).subs(x,0)
   assert vj==fr(J2)-logjac and dF==-current
   Score+=vj+current*(-beta*E+dF)
   Force+=beta*current*E+current**2+logjac
  assert 2*b==-Score-Force
print("PASS: exact adjoint Casimir, six 24-component actual forward/backward Wilson hop matrices, 18 mixed affine/left-link sign and second-jet fixtures, six full contracted force identities.")
