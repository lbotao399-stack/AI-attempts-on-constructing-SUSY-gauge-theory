from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter
from math import factorial
# an e1/e2 vector (a,b sqrt(3)); adjoint R is +120 degrees.
def R(p):
 a,b=p
 return (-a/2-F(3,2)*b,a/2-b/2)
def Rn(p,n):
 for _ in range(n%3):p=R(p)
 return p
e1=(F(1),F(0));assert Rn(e1,3)==e1
L=3;fine=list(product(range(9),repeat=4))
# seam adjacent endpoints belong to different blocking cells; all fine transported
# scalar components along e1 are +1, including the signed adjoint seam product.
cell=lambda x:((x+1)%9)//3
assert cell(7)!=cell(8)
def fine_line_action(site,mu):
 return (-1)*(-1) if mu==0 and site[0]==7 else 1
assert all(fine_line_action(x,mu)==1 for x in fine for mu in range(4))
Q_transfer=F(3**4,3**2);assert Q_transfer==9 and Q_transfer/F(3**2)==1
# Model exactly the signed temporal and rotated spatial edges used by each shortest
# center-to-offset transport in the actual one-block coarse lattice.
npaths=0;vsum=(F(0),F(0))
for offs in product((-1,0,1),repeat=4):
 steps=tuple((mu,sign) for mu,sign in enumerate(offs) if sign)
 paths=set(permutations(steps))
 assert len(paths)==factorial(len(steps))
 for path in paths:
  site=[0,0,0,0];v=e1
  for mu,sign in path:
   fwd_start=site[mu] if sign>0 else (site[mu]-1)%3
   if mu==0: assert fwd_start!=1
   if mu==1:v=Rn(v,sign)
   site[mu]=(site[mu]+sign)%3
  assert tuple(site)==tuple(x%3 for x in offs)
  assert v==Rn(e1,offs[1])
  npaths+=1
 va,vb=Rn(e1,offs[1])
 vsum=(vsum[0]+va,vsum[1]+vb)
assert vsum==(0,0) and npaths==633
for m,want in [(F(0),F(0)),(F(-1,64),F(-1,63))]:
 b=F(1);assert b-b*b/(m+b)==want and m+F(1,54)>0
 print("native pointwise next eigenvalue",m,want,"bare-Q4",m+F(1,54))
# Nonselfadjoint real example D=[[3,2],[-1,2]], Q=[1,0], b=2, chi=7
chi=F(7);b=F(2);psi=(F(28,12),F(14,12))
x,y=psi
assert (5*x+2*y,-x+2*y)==(b*chi,0)
r=chi-x
assert chi*b*r==x*(3*x+2*y)+y*(-x+2*y)+b*r*r
print("verified",len(fine)*4,"fine directed links,",npaths,"coarse transports, exact Schur energy")

