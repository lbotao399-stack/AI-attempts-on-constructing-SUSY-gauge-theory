"""Independent R122 JSharp analytic budget fixtures; exact, no imported author script."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from math import factorial
from pathlib import Path
HERE=Path(__file__).resolve().parent
for name,sub,pin in [
 ('jsharp122.md','r122_research','962be0f7cb2ce90a5e599b1fa0300e14dcc9ffd0'),
 ('JSharp122.lean','r122_research','f9d46cb90c5c29d6644f04621cb62364d1b550dd'),
 ('verify_jsharp122.py','r122_research','7bc148b98e035e1a53db6c793b07ee4ac2ef20e2'),
 ('shift_dtn119.md','r119_research','9157e3e23e51341b698f4d8486f44fcd1611127d'),
 ('imag_shift118.md','r118_research','59cce07f95b6596851604af5fdc3bbe30bd76bf6'),
 ('long_dtn119.md','r119_research','695a471e40be959e60c88169d28be7bff888f664'),
 ('heat120.md','r120_research','6c0391389494399db0bdaf33c75347e94253d6fb'),
 ('tilt_review121.md','r121_research','8c1996fa7e21218f20ed5691bf9a141abecda5ad'),
 ('temporal122.md','r122_research','10432944961d05af15cff8e53dbaf5e445a4510c'),
 ('partial_gauss119.md','r119_research','9121d6d03a4a6171531e47a7a2af204eed5ba7bf')]:
 p=HERE/name if (HERE/name).exists() else HERE.parent/sub/name
 b=p.read_bytes();assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==pin,name
# Polar, complex magnetic and electric guard at entire radius, no cosh evaluation
# by numerical optimization. For r<=1/50, exp(r)-1<=r/(1-r) <=50r/49.
r=F(1,50)
assert 2/(1-r)<F(21,10)
# If chord <=2.1r, at angle 3r the chord is >=3r-(3r)^3/24; use sin lower cubic.
assert 3-F(27,24)*r*r>F(21,10)
assert 8/(1-4*r)<9
assert 1+F(1,2)*9+F(1,2)*9<64 # two imaginary halves, two electric cuts after sqrt
assert F(6,8)/(1-2*r)<1
# Noncommuting exact real matrix source word and exact shifted gain identities
# with all original differentiated-visit slots still in order. Matrices represent
# a finite regular test algebra, not the Wilson thermal measure.
def mul(A,B):return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i in range(2) for j in range(2))
def tr(A):return A[0]+A[3]
def inv(A): return (A[3],-A[1],-A[2],A[0])
def rot(u): return ((1-u*u)/(1+u*u),-2*u/(1+u*u),2*u/(1+u*u),(1-u*u)/(1+u*u))
def invall(A):
 d=A[0]*A[3]-A[1]*A[2]
 return tuple(x/d for x in inv(A))
I=(F(1),F(0),F(0),F(1))
# Use polar/noncommuting true-inverse holds on form of multiplication;
# test that adjoint normal-order visits each variable in at most the
# original coefficient shift and inverse accumulated product.
M=[(F(1),F(1,3),F(0),F(1)),(F(1),F(0),F(1,5),F(1)),rot(F(1,7))]
count=0
for n in range(1,8):
 for axes in product(range(3),repeat=n):
  G=I
  gi=I
  for a in axes:G=mul(M[a],G);gi=mul(gi,invall(M[a]))
  assert gi==invall(G) and mul(gi,G)==I
  count+=1
# Independent polar upper via exp/tube guards and 4-face incidence in a small
# real cubic torus. Exact rational analog of angular and Cauchy exp costs.
L=4
sites=list(product(range(L),repeat=3))
def shift(p,i):return tuple((v+(j==i))%L for j,v in enumerate(p))
faces=[((p,i),(shift(p,i),j),(shift(p,j),i),(p,j))
  for p in sites for i in range(3) for j in range(i+1,3)]
edges=[(p,i) for p in sites for i in range(3)]
assert all(sum(e in P for P in faces)==4 for e in edges)
checks=0
for seed in range(81):
 theta={e:F((k*k*seed+k+seed)%8,10000) for k,e in enumerate(edges)}
 S=sum(theta.values());theta={e:v/(1+3*S) for e,v in theta.items()}
 # Normalize S <= .43 automatically.
 S=sum(theta.values());assert S<F(43,100)*F(101,100)
 T={e:F((seed*k+3*k*k+5)%11,1000) for k,e in enumerate(edges)}
 a=sum(sum(theta[e] for e in P)**2 for P in faces)
 b=sum(sum(3*T[e] for e in P)**2 for P in faces)
 c=sum(sum(theta[e]+3*T[e] for e in P)**2 for P in faces)
 assert a<=4*S*S
 assert b<=144*sum(x*x for x in T.values())
 assert c<=F(51,50)*a+51*b
 checks+=1
# Explicit cap and combined calendar via independent certified log interval.
x=F(347,50);x/=4;y=(x-1)/(x+1)
series=lambda u,n:sum(2*u**(2*k+1)/(2*k+1) for k in range(n))
upper=lambda u,n:series(u,n)+2*u**(2*n+1)/((2*n+1)*(1-u*u))
L0=series(y,16)+2*series(F(1,3),16)
L1=upper(y,16)+2*upper(F(1,3),16)
assert F(193730177,10**8)<L0<L1<F(193730178,10**8)
assert 64*L0*F(1,10**9)>F(123987313,10**15)
assert 64*L1*F(1,10**9)<F(123987314,10**15)
# independent shell price: e^x<1/(1-x) for x>0; using x=.25 sufficient.
assert F(7,10)/(1-F(1,4))<1
print(f"PASS: ten frozen blobs; exact polar/tube/imaginary scalar guards; {count} noncommuting inverse product fixtures; {checks} cubic face-incidence price checks; independently certified combined exponent interval.")
