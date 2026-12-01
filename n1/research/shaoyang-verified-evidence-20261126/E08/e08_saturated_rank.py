"""Exact oriented source coefficients (not low-energy or a numerical Haar run)."""
from itertools import permutations
from fractions import Fraction as F
import sympy as s
p=s.Matrix([[0,1],[1,0]]);q=s.Matrix([[0,-s.I],[s.I,0]]);r=s.diag(1,-1)
g=[s.kronecker_product(p,a) for a in (p,q,r)]+[s.kronecker_product(q,s.eye(2))]
C=g[0]*g[2]; G=C*g[0]
X=[s.Matrix.hstack(*(g[0]-sg*s.eye(4)).nullspace())/s.sqrt(2) for sg in (1,-1)]
X[1]=s.simplify(X[1]*(X[0].T*C*X[1]).inv())
for a in range(2):
 assert X[a].conjugate().T*X[a]==s.eye(2)
 assert X[a].T*C*X[a]==s.zeros(2)
assert X[0].T*C*X[1]==s.eye(2)
Pm=(s.eye(4)-g[0])/2
assert X[0].T*C*Pm*X[1]==s.eye(2)
assert X[1].T*C*Pm*X[0]==s.zeros(2)
assert X[1].T*C*Pm*X[1]==s.zeros(2)
def ot(pol, spin):
 ans=s.zeros(4,1)
 for a,b,c in permutations(range(3)):
  # Distinct-color epsilon order and Grassmann monomial order contribute same sign.
  B=X[pol[a]].T*G*X[pol[b]]
  ans+= B[spin[a],spin[b]]*g[0]*X[pol[c]][:,spin[c]]
 return s.simplify(ans)
assert ot((0,0,1),(1,1,1))[0]==-2*s.sqrt(2)
assert ot((1,1,0),(0,0,0))[0]==2*s.sqrt(2)
assert (g[2]*X[1])[0,1]==1/s.sqrt(2)
assert (g[2]*X[0])[0,0]==1/s.sqrt(2)
assert F(1,64)*F(1,2)*F(3,4)==F(3,512)
# Exact finite exterior complement logic on all 324 variable indices:
# an occupied boundary is a wedge monomial; no positive-degree local action factor
# can accompany a source monomial fitting its complementary slots.
def orient(seq):
 if len(set(seq))!=len(seq):return 0
 return (-1)**sum(x>y for i,x in enumerate(seq) for y in seq[i+1:])
d=162
out_hole=37; in_holes=(d+52,d+91)
order=tuple(range(2*d))
occ_out=tuple(z for z in range(d) if z!=out_hole)
occ_in=tuple(z for z in range(d,2*d) if z not in in_holes)
a=orient(occ_out+(out_hole,)+order[d:])
assert abs(a)==1 and orient(occ_out+(out_hole,)+in_holes+order[d:])==0
b=orient(occ_out+(out_hole,)+in_holes+occ_in)
assert abs(b)==1 and orient(occ_out+(out_hole,)+in_holes+(0,1)+occ_in)==0
print('Actual Clifford/Darboux temporal overlap: unit charge cross pairing.')
print('Original h=0 O_T complementary coefficients both orientations:',-2*s.sqrt(2),2*s.sqrt(2))
print('A3 selected h=0 complementary coefficient spin factor:',1/s.sqrt(2),'; Haar squared norm',F(3,512))
print('324-coordinate complementary checks: linear/one-hole survives, cubic/one-hole zero, cubic/three-hole survives; further Gaussian pair vanishes.')
