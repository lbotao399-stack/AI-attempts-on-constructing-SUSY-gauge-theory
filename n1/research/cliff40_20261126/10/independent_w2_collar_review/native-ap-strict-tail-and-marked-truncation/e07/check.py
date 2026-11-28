from fractions import Fraction as F
from itertools import combinations
from math import factorial
from hashlib import sha256
from pathlib import Path
import argparse,json
ap=argparse.ArgumentParser()
ap.add_argument('source',type=Path,help='Pinned original coherent transfer Markdown')
src=ap.parse_args().source.read_bytes()
assert sha256(src).hexdigest()=='2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3'
# Accretive skew two-block limiting cofactor: Pf(D)=s*t, first pair minor=t,
# valid at s=0 without dividing by a vanished Pfaffian.
for s,t in [(F(0),F(2)),(F(1,17),F(3)),(F(2),F(5,2))]:
 d=F(1,31)
 assert d*t<=(s+d)*(t+d)
# Complete complement-site determinant/exterior weights on a small rational fixture.
eigen=[F(1),F(2),F(7)]
d=F(1,7776)
def prod(A):
 o=F(1)
 for a in A:o*=a
 return o
for k in range(4):
 for S in combinations(range(3),k):
  a=prod(eigen[j] for j in range(3) if j not in S)
  b=prod(eigen[j]+d for j in range(3) if j not in S)
  assert a<=b<=(1+d)**3*a
q=1296; nt=6
assert 1/d==q*nt
e=F(271829,100000)
assert sum(F(1,factorial(j)) for j in range(13))+F(1,factorial(13))*F(14,13)<e<F(11,4)
TV=F(2592,216)*F(11,4)/d
assert TV==256608
def Iup(m,k=40):
 S=lambda j:F(4**(2*j+m),factorial(j)*factorial(j+m))
 return sum(S(j) for j in range(k+1))+S(k+1)/(1-F(16,(k+2)*(m+k+2)))
def angular(n):
 return 648*e**8*F((n+1)**2,4)*Iup(n+1)/(1-4*F(n+2,(n+1)**2))
assert 4*TV*angular(169)*10**187<1
assert 4*TV*angular(170)*10**189<1
print(json.dumps(dict(total_variation_upper_one_native_row=int(TV),shift=str(d),bounds=[dict(n_ge=n,one_row_hi=float(TV*angular(n)),four_rows_sum_hi=float(4*TV*angular(n))) for n in [64,128,168,169,170]],normalization='raw m0 AP Z; source hopping a cancels inverse covariance 1/a')))
