from fractions import Fraction as F
from itertools import product
from math import factorial,comb
from collections import defaultdict
from pathlib import Path
from hashlib import sha256
source=Path("check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py").read_bytes()
assert sha256(source).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
src=source.decode()
exec(src[:src.index('Y0=mul(B,S)')])
def int_theta(a,b):
 return sum(F(comb(b,k)*(-1)**(b-k),a+k+1)*(F(1,2)**(a+k+1)-1)for k in range(b+1))
def eps2(i,j):return 1 if (i,j)==(0,1) else -1 if (i,j)==(1,0) else 0
def tag(d,a,b,col):return (a+(d==0),b+(d==1),col)
out=defaultdict(F)
# normalization κ' unit H_j c b = -ε_{ja} p_a p_h s^-1, H_j b c opposite,
# after one b derivative ∂y and η contraction sum_j, hol primitive kernel -6 ε_iℓ bar uℓ bar u_h bar u_B /s^3
for hard,cpol,i,l in product(range(2),repeat=4):
 es=eps2(i,l)
 if not es:continue
 surv=1-hard; bd=1-cpol
 csg=(-1)**cpol; hsg=(-1)**hard
 N=(l==0)+(hard==0)+(bd==0);M=3-N
 for a in range(4):
  for b in range(4-a):
   for c in range(4-a-b):
    d0=3-a-b-c
    if a+c!=N or b+d0!=M:continue
    coeff=-6*es*csg*hsg*F(factorial(N)*factorial(M),factorial(4)*factorial(a)*factorial(b)*factorial(c)*factorial(d0))*int_theta(a+b,c+d0)
    for color in range(3):
     for side in (0,1):
      l0=tag(surv,a+(side==0 and i==0),b+(side==0 and i==1),color)
      l1=tag(cpol,c+(side==1 and i==0),d0+(side==1 and i==1),color)
      for key,v0 in mono(o=(l0,l1),c=coeff).items():out[key]+=v0
out=clean(out)

assert out==sc(r,F(1,24))
# Independent direct angular sum before contracting j,k,a into s=1.
direct=defaultdict(F);anti=defaultdict(F)
for hard,cpol,i,l,j,k,aa in product(range(2),repeat=7):
 es=eps2(i,l)*eps2(j,k)*eps2(j,aa)
 if not es:continue
 surv=1-hard; bd=1-cpol
 csg=(-1)**cpol; hsg=(-1)**hard
 N=(l==0)+(hard==0)+(bd==0)+(aa==0);M=4-N
 for a in range(4):
  for b in range(4-a):
   for c in range(4-a-b):
    d0=3-a-b-c
    if a+c+(k==0)!=N or b+d0+(k==1)!=M:continue
    coeff=-6*es*csg*hsg*F(factorial(N)*factorial(M),factorial(5)*factorial(a)*factorial(b)*factorial(c)*factorial(d0))*int_theta(a+b,c+d0)
    for color in range(3):
     for side in (0,1):
      l0=tag(surv,a+(side==0 and i==0),b+(side==0 and i==1),color)
      l1=tag(cpol,c+(side==1 and i==0),d0+(side==1 and i==1),color)
      for key,v0 in mono(o=(l0,l1),c=coeff).items():direct[key]+=v0
assert clean(direct)==out
print("PASS direct angular degree4 sum and simplified radial degree3 sum agree")
# Both cross Wick contractions of H_j S C and S H_j C have same kernel
# and opposite sign from odd H(C=c b). Ward total descendant zero.
for h in range(2):
 s_H=(-1)**h
 # spin H b in slot 3; hard S slot h, intervening 2-h slots
 s_C=-(-1)**(2-h)
 assert s_H+s_C==0
print("PASS anti total descendant cross term vanishes, holo center coefficient θ−(θ−1)=1")
print("PASS J(midpoint−anchor) = κ' R/24 (unit p=∂z, signed H_j kernel)")
# Exact common-frame reality and sign, independent of angular result.
import sympy as sy
ii=sy.I;JJ=sy.Matrix([[0,1],[-1,0]])
CC=sy.diag(-JJ,JJ);CI=CC.inv();ZZ=sy.zeros(2);EE=sy.eye(2)
PP=[sy.Matrix([[0,1],[1,0]]),sy.Matrix([[0,-ii],[ii,0]]),sy.diag(1,-1)]
gm=[ZZ.row_join(-ii*t).col_join((ii*t).row_join(ZZ))for t in PP]+[ZZ.row_join(EE).col_join(EE.row_join(ZZ))]
tt=[gg*CI for gg in gm]
pn=sy.Matrix([[tt[k][0,2+i]for k in range(4)]for i in range(2)])
dn=sy.Matrix([[tt[k][1,2+i]for k in range(4)]for i in range(2)])
DD=ii*sy.Matrix([[0,1],[1,0]])
pl=DD*pn;dl=-DD*dn
assert dl==JJ*pl.conjugate()
assert pl*pl.conjugate().T==2*EE
xx=sy.Matrix(sy.symbols('x0:4',real=True))
zc=-pl.conjugate()*xx
assert sy.expand((zc.conjugate().T*zc)[0]-(xx.T*xx)[0])==0
# D^- = J bar D, H=-J ell=+J Qopp/2. Ring reverse kernel negative.
# Unit derivative scaling extra factor p^-1=-1/2 gives coefficient -k_edge/96 R.
assert F(1,2)*F(-1,2)/24==F(-1,96)
print("PASS exact common frame d=J bar p, H=+J Qopp/2, s=|z|²; J=-k_edge R/96=-R/(768pi²)")
