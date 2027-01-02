"""Exact residue decomposition and torus predecessor support."""
from verify_mixed_auxiliary_contacts import *
from fractions import Fraction
# Actual valMinAbs centered convention; difference mod d for any representative.
np=0
for N in range(2,65):
 def c(x):
  r=x%N
  return r if 2*r<=N else r-N
 for x in range(N):
  y=(x-1)%N
  k=c(x)-c(y)-1
  assert k%N==0
  assert Fraction(c(x)-c(y),N)-Fraction(k//N,1)==Fraction(1,N)
  np+=1
# Charge and crossed insertion on arbitrary exterior words.
def chi(i):return 1 if i%4<2 else -1
def qr(a):return sum(chi(i) for i in range(a.bit_length()) if (a>>i)&1)%4
def chproj(P,q):return {k:v for k,v in P.items() if qr(k)==q%4}
n=0
for mask in range(1<<8):
 A={mask:1};q=qr(mask)
 for r in range(8):
  tchi=chi(r); alpha=-tchi
  cross={}
  for j in range(8):cross=add(cross,deriv(A,j),-kap(j,r))
  star=Wi(mul(W(A),gen(r)))
  assert star==add(mul(A,gen(r)),cross)
  assert chproj(mul(A,gen(r)),q+tchi)==mul(A,gen(r))
  assert chproj(cross,q-tchi)==cross
  if q==(-alpha)%4:
   assert chproj(star,0)==cross
  elif q==alpha%4:
   assert chproj(star,0)==mul(A,gen(r))
  else:
   assert chproj(star,0)=={}
  # Distinct site (four-slot sample) support: all cross contacts vanish.
  if all((not mask>>j&1) or j//4!=r//4 for j in range(8)):
   assert not cross
  n+=1
print("PASS",np,"exact centered predecessor modular chart identities;",n,"all-word actual charge/contact receiver checks")
