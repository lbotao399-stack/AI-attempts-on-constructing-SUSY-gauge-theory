from itertools import product,combinations
from math import prod
N=2;X=list(product(range(N),repeat=4))
def sh(x,k):return tuple((a+(i==k))%N for i,a in enumerate(x))
def even(x):return not (sum(x[1:])%2)
sites=[x for x in X if even(x)]
faces=[(x,i) for x in X for i in (1,2,3)]
def owner(p):
 x,i=p
 return x if even(x) else sh(x,i)
assert len(sites)==8 and all(sum(owner(p)==x for p in faces)==6 for x in sites)
def b(p): return 6+faces.index(p)%5
def a(p): return (-1)**faces.index(p)*(1+faces.index(p)%4)
B=tuple(product((1,-1),repeat=3))
I0=(1,1,1)
def xx(x,y):return tuple(a*b for a,b in zip(x,y))
def pm(a,b):
 return {z:sum(a[x]*b[xx(z,x)] for x in B) for z in B}
def slab(j,ep,M):
 out=1
 for x in [x for x in sites if x[0]==j]:
  fs=[p for p in faces if owner(p)==x]
  W=[prod(b(p)+a(p)*ep[p[1]-1]*s for p in fs)*prod(ep[p[1]-1]*s for p in fs if p in M) for s in (1,-1)]
  out*=sum(W)
 return out
def fast(M):
 A={z:int(z==I0) for z in B}
 for j in range(N): A=pm(A,{z:slab(j,z,M) for z in B})
 return A[I0]
def slow(M):
 out=0
 for z in B:
  # N=2 even parity forces second time row z as well.
  for sw in product((1,-1),repeat=len(sites)):
   S=dict(zip(sites,sw))
   signs={p:z[p[1]-1]*S[owner(p)] for p in faces}
   out+=prod(b(p)+a(p)*signs[p] for p in faces)*prod(signs[p] for p in M)
 return out
tests=[set(),{faces[0]}, {faces[0],faces[1]}, {faces[0],faces[-1]},
       {faces[0],next(p for p in faces if p!=faces[0] and owner(p)==owner(faces[0]))}]
assert all(fast(t)==slow(t) for t in tests)
R=36;V=R**4
assert V//2==839808 and 6*(R-1)==210
assert 8*(V//2)==6718464 and 64*R==2304
print(dict(native_N36_extra_bits=V//2,total_quotient_bits=V//2+210,
 native_star_pattern_evaluations=8*(V//2),native_temporal_parity_products=64*R,
 exact_mixed_signed_periodic_two_slice_receiver='5 matched queries',normalized_raw_frame=True))
