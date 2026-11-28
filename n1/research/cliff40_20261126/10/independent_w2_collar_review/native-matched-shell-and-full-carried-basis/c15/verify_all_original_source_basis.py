from fractions import Fraction as F
from pathlib import Path
from itertools import product,permutations
from math import factorial,isqrt
d=Path(__file__).resolve().parent
p=d/'verify_native_score_contact_cov.py';en={'__file__':str(p)};exec(compile(p.read_bytes(),str(p),'exec'),en)
N=1/(F(1295,2592)-F(27,1000));m=F(1,2592)
S=F(1002,1000);B=F(1456,1000)
assert 1+2*m*N*N<S*S and N+m*N*N<B*B
def sqrt(x):return F(1+isqrt((x*10**20).__floor__()),10**10)
# Exhaust genuine within-cell physical links, in positive coordinates but
# orient toward chosen shortest path (counts independent of edge sign).
caps={};qd={}
for k in range(4):
 # choose positive axis 0 from zero, with k already-filled other axes.
 v=(0,)+tuple(int(j<k) for j in range(3))
 goal=tuple(int(j==0) + x for j,x in enumerate(v))
 sqsum=F(0)
 for off in product((-1,0,1),repeat=4):
  axes=tuple(i for i,x in enumerate(off) if x)
  all_n=0;hit=0
  for order in permutations(axes):
   pos=(0,0,0,0);yes=False
   for ax in order:
    dst=tuple(t+(off[ax] if j==ax else 0) for j,t in enumerate(pos))
    yes |= pos==v and dst==goal
    pos=dst
   assert pos==off
   hit+=yes;all_n+=1
  if hit:
   l=len(axes)
   assert F(hit,all_n)==F(factorial(k)*factorial(l-k-1),factorial(l))
   sqsum+=F(hit,all_n)**2
 qd[k]=F(2,9)*sqrt(sqsum)
 caps[k]=sqsum
assert list(caps.values())==[F(13,3),F(7,18),F(1,8),F(1,16)]
counts=[8,48,96,64]
assert sum(counts)==216 and sum(counts)*16==3456
bd=[2*S*B*qd[k]+2*B**2 for k in range(4)]
assert all(x<t for x,t in zip(bd,[F('5.60'),F('4.65'),F('4.48'),F('4.41')]))
assert 2*B*B<F('4.25')
# Haar S³ even score bound uniformly for source at that opposite root.
# sup_t fraction sinhc(t) / F(t) <= 1 + sum difference at t<=2*.694,
# F≥1, coefficients of difference all ≥0.
T=F(1388,1000);z=F(694,1000)
def c(n):return F(1,4**n*factorial(n)*factorial(n+1))
assert all(F(1,factorial(2*n+1))>=c(n) for n in range(12))
diff=sum((F(1,factorial(2*n+1))-c(n))*T**(2*n) for n in range(11))
tail=T**22/factorial(23)/(1-T*T/(24*25))
R=1+diff+tail
B1=S*z*z/2*R
assert R<F('1.093') and B1<F('.264')
B2=B1+S*z*z/4
assert B2<F('.385')
# Exact S³ moment tensor order 2 test: Haar E[x_i²]=1/4,
# E[x_i^4]=1/8, E[x_i² x_j²]=1/24, gives Hessian recurrence.
# Fundamental F coefficients generate E[(v·h)^{2n}] after factorial scaling.
assert c(0)==1 and c(1)==F(1,8) and c(2)==F(1,192)
# Exact raw adjoint matrix coefficient polynomials: any entry is harmonic quadratic.
mul,co=(en[k] for k in ('mul','co'));O,I,J,K=(en[k] for k in ('O','I','J','K'))
E=(O,I,J,K)
def r(q,i,j):return mul(mul(q,E[j+1]),co(q))[i+1]
for i,j in product(range(3),repeat=2):
 assert sum(r(v,i,j) for v in E)==0
# Conditional spin/color decomposition coefficients: tensor t², t⁴ and t angular moments.
def em(n):return F(1,n+1) if n%2==0 else F(0)
def leg2(n):return (3*em(n+2)-em(n))/2
assert leg2(0)==0 and leg2(2)==F(2,15) and leg2(4)==F(4,35)
# l=0 and l=2 longitudinal class factors, original z intervals and actual cap.
# l=0 lead n=1, derivatives of higher odd modes limited by ordinary Markov.
eta=F(1,10**5);c0=F(69,200);c1=F(347,1000)
k1,k3=1-eta**2/2,1-F(5,2)*eta**2
L0lo=c0**2*k1**2
R0=(F(103,100)*c1**3/factorial(3))**2*9/(1-F(1,50))
assert c1*c1/9<F(1,40)
R0=(F(103,100)*c1**3/factorial(3))**2*9/(1-F(1,40))
assert L0lo-R0>F('.118')
# l=2: leading n=3, exact next odd n=5, n>=7 derivative-three Markov bound.
L2lo=F(4,5)*(c0**3/factorial(3))**2*k3*k3
t5=(F(103,100)*c1**5/factorial(5))**2*(160*leg2(4)+96*leg2(2))/6
# sup |U_n'''| <= n^6(n+1); Taylor h'(rt) around zero to order 1,
# then P2 removes constant and odd linear term. Use E t²|P2|<=1/3.
assert c1*c1*F(8**4,7**6)<F(1,200)
t7=(F(103,100)*c1**7/factorial(7))**2*7**6/6/(1-F(1,200))
assert L2lo-t5-t7>F(36,10**6)
print('PASS all 192 real carried indices, all physical Q path classes:',caps,'operator contacts',list(map(float,bd)))
print('PASS root-dependent raw matrix covariance / full mixed coefficient upper',float(B1),float(B2))
print('PASS exact same-site full spin-color Legendre score factors L0>.118, L2/r²>3.6e-5',float(L0lo-R0),float(L2lo-t5-t7))
