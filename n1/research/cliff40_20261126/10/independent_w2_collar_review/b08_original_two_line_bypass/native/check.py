from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
import sympy as s
from json import dumps
p=Path('/tmp/ward-N36-zero-staple-chain.539p5h/proof.md')
assert sha256(p.read_bytes()).hexdigest()=='76a8ac2586dd913b9a3120b1e70dfb3b9863e7d1f10f5a90fbd332afc5be934b'
g0=s.diag(1,1,-1,-1); I=s.I; H=s.Matrix([[0,1],[1,0]]); O=s.zeros(2)
g1=O.row_join(I*H).col_join((-I*H).row_join(O))
H2=s.Matrix([[0,-I],[I,0]])
g2=O.row_join(I*H2).col_join((-I*H2).row_join(O))
C=g0*g2
assert C.T==-C and all(g.T*C==-C*g for g in [g0,g1,g2])
B=g1*g2
assert B.T*C==-C*B and B*g0==g0*B and B**2==-s.eye(4)
pp=(s.eye(4)+g0)/2;pm=(s.eye(4)-g0)/2
qp=(s.eye(4)+g1)/2;qm=(s.eye(4)-g1)/2
X=qm*pp*qp
assert s.trace(X)==0 and s.trace(g0*X)==1
assert pp*qm*pm*qp*pp==-pp/4
assert s.trace(pp*qm*pm*qp)==s.trace(pp*qp*pm*qm)==-s.Rational(1,2)
def adj(q):
 x,y,z,w=q;b=s.Matrix([y,z,w]);J=s.Matrix([[0,-w,z],[w,0,-y],[-z,y,0]])
 return (x*x-b.dot(b))*s.eye(3)+2*b*b.T+2*x*J
R=[]
for i,j in combinations(range(4),2):
 for k,l in product([-1,1],repeat=2):
  q=[0]*4;q[i]=k/s.sqrt(2);q[j]=l/s.sqrt(2);R.append(adj(q))
assert len(R)==24
# The 24-cell reproduces original Haar quaternion degree ≤4 exactly:
for i in range(4):
 vals=[]
 for k,l in combinations(range(4),2):
  vals.extend([s.Rational(1,2) if i in (k,l) else 0]*4)
 assert sum(vals)/24==s.Rational(1,4)
 assert sum(z*z for z in vals)/24==s.Rational(1,8)
for i,j in combinations(range(4),2):
 assert sum(s.Rational(1,4) for k,l in combinations(range(4),2) if (i,j)==(k,l))*4/24==s.Rational(1,24)
assert sum(R,s.zeros(3))==s.zeros(3)
assert sum((r.T*r.T for r in R),s.zeros(3))/24==s.eye(3)/3
assert sum((s.trace(r)*r.T for r in R),s.zeros(3))/24==s.eye(3)/3
L=11; active=set(range(1,10))
assert len(active)==9 and set(range(L))-active=={0,10}
e=F(1,200);t=2*e/(1+e*e); F01=t-(3*t-4*t**3)
assert F01!=0
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m
 direct=a**-(L+3);remainder=a**(-3*(L+1))/6
 mark=F01**2
 assert direct>remainder>0
 out.append(dict(m=str(m),marked_lag11_d1=float(-mark*remainder/2),marked_lag11_d2=float(-mark*(direct+remainder)/2)))
print(dumps(dict(L=L,temporal_Haar_count=9,transverse_degree=2,original_spin_and_Pf=True,
 coefficient_c1='F^2 a^-36/6',coefficient_c2='F^2 (a^-14+a^-36/6)',numeric_display=out,whole_law=False),sort_keys=True))
