from fractions import Fraction as Q
from math import factorial,comb
from native48_polymer import nb
from native48_nonflat import qsign
from itertools import product
import json
dirs=list(product(range(4),(-1,1)))
def N(x):return {nb(x,d,s) for d,s in dirs}
x=(0,0,0,0);z=(1,1,0,0);a=(2,0,0,0)
shared=sorted(N(x)&N(z)); axshare=sorted(N(x)&N(a))
assert len(shared)==2 and len(axshare)==1
groups=[sorted(N(y)-{x,z}) for y in shared]
assert list(map(len,groups))==[6,6] and not set(groups[0])&set(groups[1])
for v in shared:
 for d,s in dirs:
  assert qsign(v if s==1 else nb(v,d,-1),d,0,1)==1
def rem(N,a):# omit n>N terms in F with g/4=a
 n=N+1
 return Q(a**n,factorial(n)*factorial(n+1))/(1-Q(a,(n+1)*(n+2)))
def F4(N=20):return sum(Q(1,factorial(j)*factorial(j+1)) for j in range(N+1))
flo=F4();fhi=flo+rem(20,1)
assert Q(159,100)<flo<=fhi<Q(8,5)
# Minimal symmetric log-density relative distortion r corresponds to any
# n_ratio outside [1/r,r]; product cross ratio=1; true ratio=F4^4.
assert flo>Q(159,100)
def block_cap(N,m):
 eps=rem(N,16)
 return ((1+eps)**m-1)/4
def harmonic_rank(D):return (D+1)*(D+2)*(2*D+3)//6
def interactions(B):
 D={}
 for u in B:
  for y in N(u):
   for t in N(y)-set(B):D[t]=D.get(t,0)+1
 return {str(j):sum(v==j for v in D.values()) for j in sorted(set(D.values()))},sum(D.values())
di=interactions((x,z));axi=interactions((x,a))
assert di[1]==108 and axi[1]==110
ret={}
for exp in (4,6,8,10,12):
 n=next(n for n in range(4,48) if Q(16,(n+2)*(n+3))<1 and block_cap(n,2)<Q(1,10**exp))
 ret[str(exp)]=dict(degree=n,diagonal_tv_upper=float(block_cap(n,2)),axial_tv_upper=float(block_cap(n,1)),rigorous_diagonal_tv_upper=str(block_cap(n,2)),max_harmonic_rank_diagonal=harmonic_rank(2*n),rank_axial=harmonic_rank(n))
print(json.dumps(dict(diagonal_pair=[x,z],axial_pair=[x,a],diag_shared_centers=shared,axial_shared_centers=axshare,
 shared_external_groups=groups,true_F2=[str(flo),str(fhi)],true_2x2_odds_lower=str(flo**4),
 minimum_uniform_symmetric_density_factor_lower='159/100',diagonal_outer_multiplicity=di,axial_outer_multiplicity=axi,threshold_table=ret,
 no_global_block_contraction=True),indent=2))
