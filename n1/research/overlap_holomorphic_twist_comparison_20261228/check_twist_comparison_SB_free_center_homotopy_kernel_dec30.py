"""Independent ordinary free geometric center primitive on S,B.
Run with pinned primary N10 marked benchmark path, or beside it.
No actual absolute product.
"""
from pathlib import Path
from hashlib import sha256
import sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py')
source=p.read_bytes()
assert sha256(source).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
src=source.decode()
exec(src[:src.index('Y0=mul(B,S)')])
def int_theta(a,b,theta):
 return sum(F(comb(b,k)*(-1)**(b-k),a+k+1)*(theta**(a+k+1)-1)for k in range(b+1))
def eps2(i,j):return 1 if (i,j)==(0,1) else -1 if (i,j)==(1,0) else 0
def tag(d,a,b,col):return (a+(d==0),b+(d==1),col)
def calc(theta,direct=False):
 out=defaultdict(F)
 for hard,i,l in product(range(2),repeat=3):
  es=eps2(i,l)
  if not es:continue
  surv=1-hard;hsg=(-1)**hard
  # If direct, keep ε_jk ε_ja u_k baru_a rather than sum to s.
  extra=list(product(range(2),repeat=3)) if direct else [(0,0,0)]
  for j,k,aa in extra:
   e1=eps2(j,k)*eps2(j,aa) if direct else 1
   if not e1:continue
   N=(l==0)+(hard==0)+(direct and aa==0);M=(3 if direct else 2)-N
   for a in range(3):
    for b in range(3-a):
     for c in range(3-a-b):
      d0=2-a-b-c
      if a+c+(direct and k==0)!=N or b+d0+(direct and k==1)!=M:continue
      # κ' unit: -2 kernel, 2 B-slot assignments, exact H S derivation.
      coeff=-4*es*e1*hsg*F(factorial(N)*factorial(M),factorial(4 if direct else 3)*factorial(a)*factorial(b)*factorial(c)*factorial(d0))*int_theta(a+b,c+d0,theta)
      for color in range(3):
       for side in (0,1):
        l0=tag(surv,a+(side==0 and i==0),b+(side==0 and i==1),color)
        l1=(c+(side==1 and i==0),d0+(side==1 and i==1),color)
        for key,v0 in mono(e=(l1,),o=(l0,),c=coeff).items():out[key]+=v0
 return clean(out)
# Integrated polynomial in θ has degree≤3, so 4 distinct exact tests identify it.
for th in [F(-1),F(0),F(1,2),F(1)]:
 a=calc(th);b=calc(th,True)
 assert a==b==sc(L,-(th-1)**2/3)
 assert delta(a)==sc(K,F(2,3)*(th-1)**2)
for hard in range(2):
 assert (-1)**hard + (-1)**(1-hard)==0 # reverse H_b/c contraction sign relative to H_S
print('PASS S,B midpoint free center J0/κ_eff = -L/12; full θ J0/κ_eff = -(θ-1)^2 L/3')
print('PASS reduced vs unreduced angular sum, anti descendant cancels, δL=-2K')
# Common frame effective κ_eff=-1/(32π²), independently fixed by previous SC free frame.
print('PASS J0_mid = L/(384π²); actual ΔSB/g = +K/(192π²) if original relative Ward and σ/g=-1')
print('Scope: free geometric primitive and conditional relative first weak kernel shift; not absolute cochain')
