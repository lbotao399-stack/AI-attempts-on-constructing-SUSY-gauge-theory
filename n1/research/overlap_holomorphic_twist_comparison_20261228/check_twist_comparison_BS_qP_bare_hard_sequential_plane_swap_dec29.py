import sympy as s
I=s.I
Z=s.zeros(2);Id2=s.eye(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[Z.row_join(-I*a).col_join((I*a).row_join(Z)) for a in sig]+[Z.row_join(Id2).col_join(Id2.row_join(Z))]
n=s.Matrix([-I,-1,0,0]);m=s.Matrix([0,0,I,-1]);pn=s.Matrix([I/2,-s.Rational(1,2),0,0]);pm=s.Matrix([0,0,-I/2,-s.Rational(1,2)])
k=s.Matrix(s.symbols('k0:4'));u,v=s.symbols('u v')
def gam(x):return sum((a*b for a,b in zip(x,G)),s.zeros(4))
def avg(f):
 z=0
 for e,c in s.Poly(s.expand(f),*k).terms():
  if any(x%2 for x in e):continue
  den=s.prod(4+2*j for j in range(sum(e)//2))
  num=s.prod(s.factorial2(x-1) if x else 1 for x in e)
  z+=c*num/den
 return s.simplify(z)
sn=k.dot(n);sm=k.dot(m); cN=-I*sn;cM=-I*sm;vg=-I*(sn*m-sm*n)
vals=[];jets=[]
for d,e in [(1,2),(2,1),(0,2),(2,0)]:
 dirs=[pm,pm,pn];slots=[3,3,2];q=u*dirs[d]+v*dirs[e];r=k+u*dirs[d];p=k+q
 b=s.Matrix([a[1,slots[e]] for a in G])
 response=-gam(p)*gam(b)*gam(r)*gam(vg)
 z2=response[2,slots[d]];z3=response[3,slots[d]]
 sN=I*p.dot(n)
 z=(-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)/6 if {d,e}=={1,2} else z2*cN/6
 a=2*u*k.dot(dirs[d])+2*v*k.dot(dirs[e]);b=2*u*k.dot(dirs[d])
 # p and r shifts are mutually null, including equal-direction shift.
 assert s.simplify(q.dot(q))==0
 den=sum((-a)**j for j in range(d+e+1))*sum((-b)**j for j in range(d+e+1))
 jet=s.expand(z*den).coeff(u,d).coeff(v,e)*(-I)**(d+e)
 ans=avg(jet); vals.append(ans);jets.append(s.Poly(jet,*k))
 print(d,e,ans,flush=True)
print('sphere residue',s.simplify(sum(vals)))
assert sum(vals)==0
H=sum(jets,s.Poly(0,*k));print('terms',len(H.terms()))
from itertools import permutations
# average monomial orbit under signed coordinate permutations
orbit={}
for e,z in H.terms():
 if any(x%2 for x in e):continue
 key=tuple(sorted(e));orbit[key]=orbit.get(key,0)+z
print('signed-permutation orbit sums',orbit)
A=k[0]**2+k[1]**2; B=k[2]**2+k[3]**2
target=2*(2*A-1)*(8*A*B-1)/3
assert s.rem(H.as_expr()-target,A+B-1,k[3])==0
print('PASS exact zero-offset H antisymmetric under two-plane exchange')

