from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial
# Adjacent correction: inverse left-source pair sign cancels ordered-field conversion.
def lhs_sign(k): return (-1)**(k*(k-1)//2)
n=0
for k in range(1,21):
 for p in range(k//2+1):
  assert (-1)**p*lhs_sign(k-2*p)*lhs_sign(k)==1
  n+=1
# Alternating clover-zero: rational unit complex fundamental plaquette z and its adjoint.
def mul(x,y):
 a,b=x;c,d=y
 return a*c-b*d,a*d+b*c
def conj(x):return x[0],-x[1]
for t in (F(0),F(1,100),F(1,20),F(1,10)):
 z=((1-t*t)/(1+t*t),2*t/(1+t*t))
 assert mul(z,conj(z))==(1,0)
 leaf={(e,d):z if e==1 else conj(z) for e,d in product((-1,1),repeat=2)}
 clover=tuple(sum(e*d*(leaf[e,d][j]-conj(leaf[e,d])[j]) for e,d in leaf) for j in (0,1))
 assert clover==(0,0)
 tr=1+2*mul(z,z)[0]
 J=F(4,64)*(6+2*tr)
 assert J==F(1,2)+mul(z,z)[0]/4
 assert (J==F(3,4))==(t==0)
 n+=3
# Fixed ordered interleavings (positions preserve order within the marked and unmarked lists).
for m in range(9):
 for k in range(m+1):
  count=sum(1 for _ in combinations(range(m),k))
  assert count==comb(m,k) and F(count,factorial(m))==F(1,factorial(k)*factorial(m-k))
  n+=1
print(f"{n} exact finite rational/sign/order checks PASS; no continuum claim.")
