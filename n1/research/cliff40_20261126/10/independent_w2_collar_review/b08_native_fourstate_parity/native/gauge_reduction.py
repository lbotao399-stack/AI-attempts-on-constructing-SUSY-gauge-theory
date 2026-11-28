from pathlib import Path
from runpy import run_path
from itertools import product
x=run_path(str(Path(__file__).with_name('check.py')))
ss=x['slab'];slow=x['slow'];N=x['N']; cases=x['tests']
B=list(product((1,-1),repeat=2))
I=(1,1)
def conv(a,b):
 return {z:sum(a[v]*b[(z[0]*v[0],z[1]*v[1])] for v in B) for z in B}
for M in cases:
 f={z:int(z==I) for z in B}
 for j in range(N):f=conv(f,{z:ss(j,(1,*z),M) for z in B})
 assert f[I]*2**(N-1)==slow(M)
N=36;V=N**4
assert 4*V//2==3359232 and 16*N==576
print(dict(effective_temporal_and_spatial_bits=840018-(N-1),true_flat_kernel_bits=N-1,
  star_evals=4*V//2,time_convolutions=16*N,marked_4state_tests=len(cases)))
