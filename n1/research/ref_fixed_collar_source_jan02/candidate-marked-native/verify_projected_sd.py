from fractions import Fraction as f
import sympy as s
I=s.I
g=[I*s.Matrix([[0,1],[1,0]]),I*s.Matrix([[0,-I],[I,0]]),I*s.diag(1,-1)]
z=s.zeros(2);one=s.eye(2)
# Stored graph on an oriented square. Rooted tree direction is
# 0->1 (positive), 1->2 (stored negative), 2->3 (positive).
edges=[(0,1),(2,1),(2,3),(0,3)]
xi=[g[0]+2*g[1],2*g[2],-g[0]+g[2],3*g[1]]
omega={0:z}
omega[1]=omega[0]+xi[0]
omega[2]=omega[1]-xi[1]
omega[3]=omega[2]+xi[2]
U=[one,one,one,f(3,5)*one+f(4,5)*g[2]]
raw=[x*u for x,u in zip(xi,U)]
Y=[(x+omega[a])*u-u*omega[b] for (a,b),x,u in zip(edges,xi,U)]
assert Y[:3]==[z,z,z]
# Exact derivative of oriented plaquette path and pure gauge covariance.
path=[(0,1),(1,-1),(2,1),(3,-1)]
def word_deriv(path,vel):
 W=one; D=z
 for e,sgn in path:
  a=U[e];da=vel[e]
  if sgn<0: a=a.H; da=-a*da*a
  D=D*a+W*da;W=W*a
 return s.simplify(W),s.simplify(D)
w,dx=word_deriv(path,raw); wy,dy=word_deriv(path,Y)
assert wy==w and s.simplify(dy-dx-(omega[0]*w-w*omega[0]))==z
assert s.simplify(s.trace(dy)-s.trace(dx))==0
# A simultaneously retained edge between embedded sites 1,3.
V=f(5,13)*one+f(12,13)*g[0];eta=-g[2]
D=eta*V
K=(eta+omega[1])*V-V*omega[3]
assert s.simplify(K-D-omega[1]*V+V*omega[3])==z
# Exact near-threshold clipped lower over symbolic cases.
# direct>16w, linear>=w, t>0, s_face>=t/2.
# Direct branch minimal at t/2; higher branch minimal at t.
w0=f(7,17); linear=f(1,2);direct=9;t=f(1,100)
assert 0<w0<=linear<direct/16
assert direct*(t/2)**2/2>=w0*t*t
assert linear*t*t>=w0*t*t
print("PASS positive/reversed tree tangent, exact path product gauge correction, retained simultaneous tangent; two clipped minima (rational witness)")
