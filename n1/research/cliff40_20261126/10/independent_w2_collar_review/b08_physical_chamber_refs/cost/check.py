from fractions import Fraction as F
from itertools import product, combinations
N=18;vs=N**3;origin=(0,0,0)
def sh(x,i):
 a=list(x);a[i]=(a[i]+1)%N;return tuple(a)
def edge(x,i):return tuple(sorted((x,sh(x,i))))
plaques=[(x,{edge(x,0),edge(sh(x,0),1),edge(sh(x,1),0),edge(x,1)})
 for x in product(range(0,N,2),range(0,N,2),range(N))]
plaques=[(x,p) for x,p in plaques if all(origin not in e for e in p)]
assert len(plaques)==1457
assert all(len(p)==4 for _,p in plaques)
assert len(set.union(*(p for _,p in plaques)))==4*1457
# J >= 15/2 gives exp(2J) > (27/10)^15 > 2^21 and t >= 1-2^-20.
assert F(27,10)**15>2**21
t=1-2/F(27,10)**15; r=(1-t**4)/(1+t**4)
assert r<F(1,2**19)
K=930
assert K<=len(plaques) and 19*K-3*vs==174
# Exact even-subgraph arithmetic on two disjoint negative square cycles; joining by a bridge
# cannot change either condition, because an even graph cannot contain a bridge.
E=[(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(3,4)]
w=[F(2,3),F(3,4),F(4,5),F(7,8),F(3,5),F(4,7),F(5,9),F(7,10),F(1,2)]
def exact(neg, boundary=set()):
 z=F(0)
 for b in range(1<<len(E)):
  S=set();a=F(1)
  for k,e in enumerate(E):
   if (b>>k)&1:
    S.symmetric_difference_update(e);a*=w[k]*(-1 if k in neg else 1)
  if S==boundary:z+=a
 return z
T1,T2=F(1),F(1)
for a in w[:4]:T1*=a
for a in w[4:8]:T2*=a
assert exact({0,5})/exact(set())==(1-T1)*(1-T2)/((1+T1)*(1+T2))
assert abs(exact({0,5},{0,7})) <= exact(set(),{0,7})*(1-T1)*(1-T2)/((1+T1)*(1+T2))
print(dict(native_disjoint_plaquettes=1457,threshold_K=K,all_spatial_center_bits=3*vs,
  aggregate_relative_bound='2^-174',per_cycle_exact_bound=float(r),directed_signed_fixture='2 cycles + bridge'))
