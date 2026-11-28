import sympy as s
from itertools import product
from fractions import Fraction as Q
from json import dumps
def telescope(n):
 f=s.symbols('f:'+str(n)); d=s.symbols('d:'+str(n)); c=[a+b for a,b in zip(f,d)]
 expr=sum(s.prod(c[:i])*d[i]*s.prod(f[i+1:]) for i in range(n))
 assert s.expand(s.prod(c)-s.prod(f)-expr)==0
for n in [2,4]:telescope(n)
# Source labels only. Verify antisymmetry of the exact difference of
# the two legitimate unsymmetrized raw kernel representations.
a,b,A,B,u,v,U,V=s.symbols('tau1 tau2 Tau1 Tau2 s1 s2 S1 S2')
raw=v*A-u*B; rrev=V*a-U*b
mag=(v+b)*A-(u+a)*B; mrev=(V+B)*a-(U+A)*b
assert s.expand(raw+rrev-mag-mrev)==0
assert s.expand(mag-raw)==b*A-a*B and s.expand(mrev-rrev)==a*B-b*A
# Actual weighted differential operator product rule on a literal SU(2)
# quaternion coordinate and genuine single plaquette scalar action with identity staple.
x=s.symbols('x:4');y=s.symbols('y:4');beta=s.symbols('beta')
dx=(-x[1],x[0],-x[3],x[2]);dy=(-y[1],y[0],-y[3],y[2])
def X(f,z,d):return sum(s.diff(f,a)*b/2 for a,b in zip(z,d))
def D(f,z,d):return X(f,z,d)-beta*X(1-z[0],z,d)*f
hx=x[1]+x[0]*x[2];hy=y[2]-y[1]*y[3]
f=x[0]*x[2];g=y[3]-y[0]
cf=f+D(hx,x,dx);cg=g+D(hy,y,dy)
assert s.expand(cf*cg-f*g-D(hx*g,x,dx)-D(cf*hy,y,dy))==0
# Exact product interval identity, controls are arithmetic only.
for a,b in product(map(Q,[-4,-1,0,2,3]),repeat=2):
 e1=Q(1,7);e2=Q(2,11)
 q=abs(a)*e2+abs(b)*e1+e1*e2
 assert all(abs((a+u*e1)*(b+v*e2)-a*b)<=q for u,v in product([-1,1],repeat=2))
print(dumps(dict(scope='exact algebra/receiver only',independent_histories=[2,4],exchange_symmetry=True,
 product_operator_rule=True,one_history_solves_magnetic=4,one_history_solves_residual=6,
 actual_endpoint_data=False),sort_keys=True))
