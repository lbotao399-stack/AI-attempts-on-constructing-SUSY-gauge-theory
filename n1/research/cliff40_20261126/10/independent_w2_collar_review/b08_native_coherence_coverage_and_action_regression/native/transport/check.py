from fractions import Fraction as F
from itertools import product,combinations
from decimal import Decimal
from ising_interval import Directed
D=Directed();pt=D.point
N=36;r=F(3341,25000);h=F(33,250)
cos=(1-r*r)/(1+r*r)
cos4=8*cos**4-8*cos**2+1
assert cos4>0
assert cos4**2+h*h*(1-cos4**2)<F(1,4)
S=1-cos4+20*(1-cos)
def lg(x,n=150):
 q=F(x-1,x+1);z=2*sum(q**(2*j+1)/F(2*j+1) for j in range(n))
 return z,z+2*q**(2*n+1)/((2*n+1)*(1-q*q))
beta=D.interval(tuple(8*(a+b) for a,b in zip(lg(2),lg(3))))
transport=D.mul(pt(h),D.exp(D.neg(D.mul(beta,pt(S)))))
prob=D.div(transport,D.add(pt(1),transport))
K=(N//2)**2*(N//3)**2
assert K==46656 and prob.lo>Decimal('3.55e-9')
p=F(355,10**11)
gain=K*p-K*(K-1)*p*p/2
assert gain>F(16,10**5)
# Actual plaquette incidence on a periodic N=6 basic repeated supercell.
M=6
def sh(x,i,k=1):
 a=list(x);a[i]=(a[i]+k)%M;return tuple(a)
def edges(x,i,j):return {(x,i),(x,j),(sh(x,i),j),(sh(x,j),i)}
placement=list(product(range(0,M,2),range(0,M,3),range(0,M,3),range(0,M,2)))
seen=set()
for x in placement:
 star=edges(x,1,2)
 faces=set()
 for z,mu in star:
  for nu in set(range(4))-{mu}:
   p,q=sorted((mu,nu))
   for y in (z,sh(z,nu,-1)):
    face=(y,p,q); assert (z,mu) in edges(*face);faces.add(face)
 assert len(faces)==21
 assert [len(edges(*f)&star) for f in faces].count(4)==1
 assert [len(edges(*f)&star) for f in faces].count(1)==20
 assert not (seen&faces);seen|=faces
print(dict(beta=beta.wire(),exact_collar_shift_r=str(r),cos_theta=float(cos4),cost=float(S),
 guaranteed_single_block_defect=prob.wire(),native_disjoint_blocks=K,
 physical_pure_Wilson_coherent_full_set_upper='1-0.00016',analytic_homeomorphism='ordered cumulative Haar variables'))
