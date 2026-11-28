from fractions import Fraction as F
from itertools import product
from math import comb
from json import dumps
import sympy as s
N=36; frozen={35,0,10,11,12,13}; live=set(range(N))-frozen
assert ((0-1)%N) in frozen and 0 in frozen and 10 in frozen and 11 in frozen
assert all(not ({t,(t+1)%N}&{0,11}) for t in live)
even=lambda x:sum(x)%2==0
def lift(x):assert not even(x);return (-1)**((sum(x)-1)//2)
def sh(x,i,j):return tuple((x[k]+(j if i==k else 0))%N for k in range(3))
n=0
for x in product(range(N),repeat=3):
 if not even(x):continue
 n+=1
 for i in range(3):
  assert not even(sh(x,i,1)) and not even(sh(x,i,-1))
  assert lift(sh(x,i,1))+lift(sh(x,i,-1))==0
assert n*len(live)==699840
# Original SU2 pure Haar moment of a diagonal SO3 adjoint entry
# R11=q0²+q1²−q2²−q3². E q_i^4=1/8; E q_i² q_j²=1/24.
signs=[1,1,-1,-1]
assert sum(signs)==0
second=4*F(1,8)+sum(2*signs[i]*signs[j]*F(1,24)for i in range(4) for j in range(i))
assert second==F(1,3)
# The actual magnetic clover on time slices 0,11 follows the four ordered leaves.
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):return a[0],-a[1]
e=F(1,200);r=((1-e*e)/(1+e*e),2*e/(1+e*e)); one=(F(1),F(0))
rs=[one,r,mul(r,r),mul(mul(r,r),r)]
def clov(t,x):
 def link(y,j):return rs[y[1]%4] if j==2 and y[0] in (0,11) else one
 def leaf(steps):
  y=[t,x,0,0];P=one
  for j,n in steps:
   if n<0:y[j]-=1
   P=mul(P,link(y,j) if n>0 else inv(link(y,j)))
   if n>0:y[j]+=1
  return P
 return sum(leaf(a)[1] for a in [((1,1),(2,1),(1,-1),(2,-1)),((2,1),(1,-1),(2,-1),(1,1)),((1,-1),(2,-1),(1,1),(2,1)),((2,-1),(1,1),(2,1),(1,-1))])/2
assert clov(0,0)==clov(11,0)==r[1]-rs[3][1]!=0
assert clov(13,0)==0
# Verify native spin slot distinction for gamma0 diagonal, C offdiagonal.
I=s.I;P=s.diag(0,0,1,1);C=s.zeros(2).row_join(s.eye(2)).col_join((-s.eye(2)).row_join(s.zeros(2)))
S=C*P
assert S.rank()==2
assert {i for i in range(4)if any(S[i,j]!=0 for j in range(4))}=={0,1}
assert {j for j in range(4)if any(S[i,j]!=0 for i in range(4))}=={2,3}
print(dumps(dict(actual_conditional_links=n*len(live),uniform_local_width='36^-48 at beta=4log36',
 all_staples_zero_real_exterior=True,local_non_gaussian_quartic='1/3',nonzero_real_magnetic_clovers=True,
 full_signed_contracted_amp='not inferred'),sort_keys=True))
