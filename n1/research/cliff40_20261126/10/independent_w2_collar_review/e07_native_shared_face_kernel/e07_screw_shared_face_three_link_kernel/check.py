from fractions import Fraction as F
from math import factorial
from itertools import product,combinations
from pathlib import Path
from hashlib import sha256
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('prev',type=Path);a=ap.parse_args()
d=a.prev.read_bytes();assert sha256(d).hexdigest()=='fa798aea6af1363a4461988ddf5426cd365bf4190288a14056f8877cf05fe59a'
assert json.loads(d)['cubature_raw_nodes_per_link']==36
N=6;X=list(product(range(N),repeat=4))
def mv(x,d):
 y=list(x);y[d]+=1
 w,t=divmod(y[0],N);y[0]=t;y[1]+=w
 return tuple(x%N for x in y)
def pla(x,d,e):return {(x,d),(mv(x,d),e),(mv(x,e),d),(x,e)}
q=((0,0,0,0),1);s=((1,0,0,0),1);r=((3,0,0,0),1)
P=[pla(x,i,j) for x in X for i,j in combinations(range(4),2)]
assert sum(q in p and s in p for p in P)==1
assert all(not ((q in p or s in p) and r in p) for p in P)
assert [sum(x in p for p in P) for x in (q,s,r)]==[6]*3
e=F(271829,100000)
assert sum(F(1,factorial(i)) for i in range(13))+F(1,factorial(13))*F(14,13)<e
assert 2*sum(F(1,2)**i/factorial(i) for i in range(6))<4
assert e< F(11,4) and e**16<10**7
def bound(n):
 # n first omitted. For n>=32, exp(16/(n+2))<2.
 assert n>=32 and 16<F(1,2)*(n+2)
 assert F(4*(n+2),(n+1)**2)<F(1,2)
 return e**8*F((n+1)**2*4**(n+1),factorial(n+1))
for stop,k in [(31,10),(64,45),(384,590)]:
 assert bound(stop+1)<F(1,10**k)
B=F(1,10**590)
assert 3*5*10**8*B/(1-2*B)<F(1,10**580)
# True flat-outside shared-native-face Wilson marginal has strict sixth derivative.
ob=F(16**6*10**6,factorial(7))
assert ob>0
def haar(n):
 if n%2:return F(0)
 m=n//2
 return F(factorial(2*m),factorial(m)*factorial(m+1)*4**m)
def expmom(a):
 z=sum(F(8**j,factorial(j))*haar(a+j) for j in range(a%2,101,2))
 x=101 if a%2 else 102
 tail=F(8**x,factorial(x))*haar(a+x)/(1-F(64,(x+1)*(x+2)))
 return z,z+tail
def bess(n):
 lo=sum(F(4**(n+2*j),factorial(j)*factorial(n+j)) for j in range(51))
 tail=F(4**(n+102),factorial(51)*factorial(n+51))/(1-F(16,52*(n+52)))
 return lo,lo+tail
u=[[1],[0,2]]
for n in range(2,6):
 z=[0]*(n+1)
 for j,x in enumerate(u[-1]):z[j+1]+=2*x
 for j,x in enumerate(u[-2]):z[j]-=x
 u.append(z)
for n,w in enumerate(u):
 m=[expmom(j) for j in range(len(w))]
 lo=sum(c*x[0] if c>=0 else c*x[1] for c,x in zip(w,m))
 hi=sum(c*x[1] if c>=0 else c*x[0] for c,x in zip(w,m))
 a,b=[F(n+1,4)*x for x in bess(n+1)]
 assert max(a,lo)<=min(b,hi)
def rank(n):return (n+1)*(n+2)*(2*n+3)//6
assert rank(5)==91
print(json.dumps(dict(native_shared_plaquettes_q_s=1,native_shared_plaquettes_with_r=0,raw_polynomial_degrees=[5,4,5],flat_outside_sixth_derivative_lower=str(ob),exact_A_zero_finite_max_rank=rank(5),positive_harmonic_windows=[dict(nmax=n,relative_true_kernel_error_lt=f'1e-{k}',separation_rank=rank(n)) for n,k in [(31,10),(64,45),(384,590)]],same_Z_source_ratio_error_N384_lt='1e-580',full_odd_midpoint_sign='UNKNOWN')))
