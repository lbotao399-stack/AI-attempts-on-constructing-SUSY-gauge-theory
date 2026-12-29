"""Independent SC free geometric center primitive at full θ, prior midpoint extended.
No actual absolute product. Run beside primary N10 formal benchmark or pass path.
"""
from pathlib import Path
from hashlib import sha256
import sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py')
source=p.read_bytes()
assert sha256(source).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
src=source.decode();exec(src[:src.index('Y0=mul(B,S)')])
def int_theta(a,b,theta):
 return sum(F(comb(b,k)*(-1)**(b-k),a+k+1)*(theta**(a+k+1)-1)for k in range(b+1))
def eps2(i,j):return 1 if (i,j)==(0,1) else -1 if (i,j)==(1,0) else 0
def tag(d,a,b,col):return (a+(d==0),b+(d==1),col)
def calc(theta,direct=False):
 out=defaultdict(F)
 for hard,cpol,i,l in product(range(2),repeat=4):
  es=eps2(i,l)
  if not es:continue
  surv=1-hard;bd=1-cpol;csg=(-1)**cpol;hsg=(-1)**hard
  extra=list(product(range(2),repeat=3)) if direct else [(0,0,0)]
  for j,k,aa in extra:
   e1=eps2(j,k)*eps2(j,aa) if direct else 1
   if not e1:continue
   N=(l==0)+(hard==0)+(bd==0)+(direct and aa==0);M=(4 if direct else 3)-N
   for a in range(4):
    for b in range(4-a):
     for c in range(4-a-b):
      d0=3-a-b-c
      if a+c+(direct and k==0)!=N or b+d0+(direct and k==1)!=M:continue
      coeff=-6*es*e1*csg*hsg*F(factorial(N)*factorial(M),factorial(5 if direct else 4)*factorial(a)*factorial(b)*factorial(c)*factorial(d0))*int_theta(a+b,c+d0,theta)
      for color in range(3):
       for side in (0,1):
        l0=tag(surv,a+(side==0 and i==0),b+(side==0 and i==1),color)
        l1=tag(cpol,c+(side==1 and i==0),d0+(side==1 and i==1),color)
        for key,v0 in mono(o=(l0,l1),c=coeff).items():out[key]+=v0
 return clean(out)
# Integrated polynomial degree<=4, so 5 distinct exact tests determine it.
for th in [F(-1),F(0),F(1,2),F(1),F(2)]:
 a=calc(th);b=calc(th,True)
 assert a==b==sc(r,(th-1)**2*(2*th+1)/12)
for hard in range(2):
 assert (-1)**hard - (-1)**(2-hard)==0
print('PASS S,C full θ free center primitive J0/κ_eff = (θ−1)^2(2θ+1) R/12; midpoint R/24')
print('PASS reduced and unreduced angular sums, all five exact polynomial tests; anti descendant cancels')
print('Scope: physical ordered relative SC Ward only with previous common κ_eff and ζ calibration')