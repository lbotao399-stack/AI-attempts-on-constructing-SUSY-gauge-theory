import sys,hashlib,json
sys.set_int_max_str_digits(20000)

from pathlib import Path
from itertools import product
import sympy as s
pin=Path(__file__).with_name("check.py")
assert hashlib.sha256(pin.read_bytes()).hexdigest()=="1430cb2dbf882352eac6335a3c555b51a492ce0a35acbebc46aa0d2f83e1d814"
sys.path.insert(0,str(pin.parent))
from check import G,C,pf,ad,signed_block
Q=s.QQ.algebraic_field(s.sqrt(3)); cv=lambda x:Q.from_sympy(s.sympify(x))
r3=s.sqrt(3)
sp=list(map(cv,[1,s.Rational(1,2),s.Rational(-1,2),-1,s.Rational(-1,2),s.Rational(1,2)]))
tm=list(map(cv,[r3/2,0,-r3/2,-r3/2,0,r3/2]))
def green(m):
 sums=[Q.zero]*3
 for t,x,y,z in product(tm,sp,sp,sp):
  c=[t,x,y,z]
  a=cv(4+m)-sum(c,Q.zero)
  den=a*a+sum((Q.one-cs*cs for cs in c),Q.zero)
  sums[0]+=a/den
  sums[1]+=x*a/den
  sums[2]+=(Q.one-x*x)/den
 totals=[Q.to_sympy(v/Q(6**4)) for v in sums]
 assert all(t.is_Rational for t in totals),totals
 return totals
def test(m):
 n0,a,b=green(m); dim=12
 def full(x):return s.kronecker_product(x,s.eye(3))
 Dg=s.BlockMatrix([[n0*s.eye(dim),full(a*s.eye(4)-b*G[1])],[full(a*s.eye(4)+b*G[1]),n0*s.eye(dim)]]).as_explicit()
 cc=s.diag(full(C),full(C)); g=Dg*cc.inv()
 assert g==-g.T
 u0,k0,_=signed_block(1,s.zeros(3),1)
 U=u0; Z=U.T*g*U; assert Z==-Z.T
 A=s.eye(12)
 # C(q) support chosen spatial edge from x=0 to y=e1 (native index 36).
 uvar=s.Symbol("u")
 nodes=[]
 def point(j,direction):
  t=s.Rational(j,17); w=(1-t*t)/(1+t*t); v=2*t/(1+t*t)
  # At same w but a different exact axis, compare gauge-color invariance.
  q=(w,*(v*v0 for v0 in direction))
  R=ad(q); u,k,d=signed_block(1,R-s.eye(3),1); assert u==U
  ratio=pf(s.BlockMatrix([[Z,A],[-A,k]]).as_explicit())
  assert ratio.is_Rational and ratio>0
  det=(s.eye(24)+Dg*cc.inv()*d).det(method="domain-ge")
  assert det==ratio**2
  return w*w,ratio
 for j in range(7): nodes.append(point(j,(1,0,0)))
 p=s.Poly(s.interpolate(nodes,uvar),uvar)
 assert p.degree()<=6 and p.eval(1)==1
 assert all(c>0 for c in p.all_coeffs())
 assert p.eval(0)>s.Rational(88,100)
 for j in range(7,15):
  u,v=point(j,(s.Rational(3,5),s.Rational(4,5),0)); assert p.eval(u)==v
 return dict(mass=str(m),V=1296,native_axis=1,source_sites=[0,36],fourier_modes=1296,green=[str(x) for x in [n0,a,b]],fit_nodes=7,heldout_nodes=8,degree=p.degree(),ratio_polynomial=str(p.as_expr()),max_ratio_exact="1",min_ratio_exact=str(p.eval(0)),min_ratio_approx=float(p.eval(0)),green_head_sha256=hashlib.sha256(str(Dg).encode()).hexdigest(),direction_crosscheck=True,all_ratios_oriented_positive=True)
if __name__=="__main__":
 for m in [s.Integer(0),-s.Rational(222399981598543,18446744073709551616),-s.Rational(222399981598543,9223372036854775808)]:
  out=test(m); print(json.dumps(out,sort_keys=True))
