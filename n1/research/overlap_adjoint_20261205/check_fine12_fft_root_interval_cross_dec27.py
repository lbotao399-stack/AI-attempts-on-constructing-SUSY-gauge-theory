from pathlib import Path
import numpy as np, itertools as it, mpmath as mp
P=Path(__file__).resolve().parent;N=12
Q=np.load(P/'cert_q_scalar_fft_fine12_bounds_dec27.npz')['Q']
assert Q.shape==(N,N,N,N,4,4,2)
assert np.all(Q[...,0]<=Q[...,1])
assert np.array_equal(Q[...,0],-Q[...,1].swapaxes(-2,-1))
assert np.all(Q[...,range(4),range(4),:]==0)
def dn(x):return np.nextafter(x,-np.inf)
def up(x):return np.nextafter(x,np.inf)
# Independent signed wave indices and high-precision outward roots for midpoint gradient.
mp.iv.dps=60
d=[]
for k in range(N):
 k=((k+N//2)%N)-N//2
 if k==0:d.append((0.,0.));continue
 s=2*mp.iv.sin(mp.iv.pi*k/N);d.append((dn(float(s.a)),up(float(s.b))))
d=np.array(d);g=np.meshgrid(*[np.arange(N)]*4,indexing='ij',sparse=True)
for col in range(4):
 acc_lo=np.zeros((N,)*4);acc_hi=acc_lo.copy()
 for i in range(4):
  q=Q[...,i,col,:];a=d[g[i]]
  candidates=np.stack([q[...,u]*a[...,v] for u,v in it.product([0,1],repeat=2)],axis=-1)
  acc_lo=dn(acc_lo+dn(candidates.min(axis=-1)));acc_hi=up(acc_hi+up(candidates.max(axis=-1)))
 assert np.all(acc_lo<=0) and np.all(acc_hi>=0),col
# Symmetry-forced zeros remain enclosed.
k=np.indices((N,)*4)
zeros=np.any(k[[0,2,3]]==N//2,axis=0)|np.all(k[[0,2,3]]==0,axis=0)
assert np.all(Q[zeros,...,0]<=0) and np.all(Q[zeros,...,1]>=0)
# Independent alias half-angle sign correction; compare direct interval tables.
for p in ('1000','2000'):
 v=np.array(list(map(int,p)));ls=np.array(list(it.product(range(-1,2),repeat=4)))
 actual=v+4*ls;signed=(actual+6)%12-6
 phase=np.where(((actual-signed)//12)%2==0,1,-1)
 pair=phase[:,:,None]*phase[:,None,:]
 a=Q[tuple((actual%12).T)]
 a=np.where(pair[...,None]>0,a,-a[...,::-1])
 b=np.load(P/('cert_q_scalar_clifford_fine12_p'+p+'_bounds_dec27.npz'))['Q']
 assert np.all(a[...,0]<=b[...,0]) and np.all(a[...,1]>=b[...,1]),p
print('PASS full fine12 interval skew, four exact midpoint-null enclosures, symmetry zero locations',np.count_nonzero(zeros),'direct p1000 and p2000 nested')
