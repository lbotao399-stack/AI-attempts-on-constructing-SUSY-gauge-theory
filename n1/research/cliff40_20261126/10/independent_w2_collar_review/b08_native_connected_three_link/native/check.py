from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from json import dumps
f=Path('/tmp/ward-N36-bypass-fourth.o9HPgK/check.py')
assert sha256(f.read_bytes()).hexdigest()=='b51ce9e019226d5c60e5378442e901837ad42658deeddd305ad8ef475b3b5fd5'
exec(compile(f.read_text().split("t=s.symbols('t')")[0],str(f),'exec'))
H2=s.Matrix([[0,-i],[i,0]])
g2=O.row_join(i*H2).col_join((-i*H2).row_join(O))
D=(s.eye(4)+g2)/2
assert D*(s.eye(4)-D)==s.zeros(4)
for X,targets in [(A,[x*x*y/2,-x*x*y**3*z/8]),(B,[x*x*y/(2*z),-x*x*y**3/(8*z*z)])]:
 for source,target in zip([X*G,X*T*G],targets):
  Y=-x*D*source[12:16,:4]
  eq(s.trace(Y),target);eq(s.trace(g0*Y),target)
# Haar real rotation traces by exact quaternion moments. T=4 q0²−1.
r=s.symbols('r'); C1=4*r*r-1; C2=1+2*(2*(2*r*r-1)**2-1)
def h(z):
 out=F(0)
 for (k,),c in s.Poly(z,r).terms():
  if k%2==0:out+=F(int(c))*F(s.binomial(k,k//2),2**k*(k//2+1))
 return out
assert [h(C1),h(C2),h(C1*C1)]==[0,1,1]
assert -F(1,8)*h(C2)/3+F(1,4)*h(C1*C1)/3==F(1,24)
assert (F(4)-F(1,2592))**-24/12<F(1,2**51)
eta=F(1,200);e=2*eta/(1+eta**2);A=-2*e+4*e**3;B=2*e
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m
 C=-A*B*a**-38/48
 assert 0<C<-A*B*a**-14/4*F(1,2**51)
 out.append([str(m),float(C)])
print(dumps(dict(support_three_variables=True,vanishing_tag='w*z0^2*zL',nonzero_tag='w*z0*zL^2',
 physical_d1_d2=out,connected_color_covariance='I/3',full_law=False),sort_keys=True))
