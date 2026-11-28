from pathlib import Path
from hashlib import sha256
from math import factorial
from fractions import Fraction as Q
from json import dumps
import sympy as s
P=Path('/tmp/ward-N36-extensive-link.ckEKkD/proof.md')
assert sha256(P.read_bytes()).hexdigest()=='256c010a939d37ce35571a3890db121fffe93b4920423c40cafa0659a528290c'
x,y,z,w=s.symbols('x y z w',real=True);q=(x,y,z,w)
a=s.Matrix([y,z,w]);J=s.Matrix([[0,-w,z],[w,0,-y],[-z,y,0]])
R=(x*x-a.dot(a))*s.eye(3)+2*a*a.T+2*x*J
E=s.kronecker_product(R,R);S=s.zeros(9)
for i in range(3):
 for j in range(3):S[3*i+j,3*j+i]=1
v=s.Matrix([int(i==j)for i in range(3)for j in range(3)])
p0=v*v.T/3;p1=(s.eye(9)-S)/2;p2=(s.eye(9)+S)/2-p0
assert [p.rank() for p in [p0,p1,p2]]==[1,3,5]
for i,p in enumerate([p0,p1,p2]):
 assert p.T==p and p*p==p
 for j,t in enumerate([p0,p1,p2]):
  if i!=j:assert p*t==s.zeros(9)
 assert all(s.expand(z0)==0 for z0 in p*E-E*p)
def haar(f):
 out=0
 for powers,c in s.Poly(f,*q).terms():
  if any(k%2 for k in powers):continue
  k=sum(powers)//2
  x0=s.prod(Q(factorial(p),4**(p//2)*factorial(p//2)) for p in powers)
  out+=c*x0/factorial(k+1)
 return out
assert R.applyfunc(haar)==s.zeros(3)
assert E.applyfunc(haar)==p0
sector=[]
for i in [0,1,2,3]:
 for j in [0,1,2,3]:
  v0=int(i in (1,2))+int(j in (1,2))
  sector.append(([1,0,0],[0,1,0],[1,1,1])[v0])
assert list(map(sum,zip(*sector)))==[8,12,4]
assert 8+12*3+4*5==64
assert Q(1,4*2*3)==Q(1,24) and Q(1,16*2*3*4*5)==Q(1,1920)
print(dumps(dict(occupancies=16,rank_zero_staple=8,rank_nonzero_staple=64,
 spin_multiplicities=[8,12,4],true_Haar_vector_pair_projector='vv^T/3',whole_current_sign=False),sort_keys=True))
