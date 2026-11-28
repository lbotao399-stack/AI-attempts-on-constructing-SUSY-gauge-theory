from pathlib import Path
from hashlib import sha256
import json, itertools
from mpmath import iv
iv.dps=45
work=Path('e07_kl_free_wide_link_complement.py')
native=Path('/tmp/susy-near-zero-archive.FvCEaK')
pins={'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d','wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'}
assert all(sha256((native/n).read_bytes()).hexdigest()==h for n,h in pins.items())
a=iv.sqrt(3)/2; b=iv.mpf(1)/2
C=[1,a,b,0,-b,-a,-1,-a,-b,0,b,a]
S=[C[(3-i)%12] for i in range(12)]
G=list(itertools.product(range(6),repeat=4)); I={x:i for i,x in enumerate(G)}
V=[]
for p in G:
 k=[2*p[j]+int(j==0) for j in range(4)]
 w=4-iv.mpf(2)/10**9-sum(C[y]for y in k); d=iv.mpf(w*w+sum(S[y]*S[y]for y in k))
 assert d.a>0
 V.append([iv.mpc(w/d)]+[iv.mpc(0,-S[y]/d)for y in k])
for j in range(4):
 W=[]
 fac=[[iv.mpc(C[((2*p+int(j==0))*n)%12],S[((2*p+int(j==0))*n)%12])/6 for p in range(6)] for n in range(6)]
 for v in G:
  U=[V[I[v[:j]+(p,)+v[j+1:]]] for p in range(6)]
  W.append([sum(fac[v[j]][p]*U[p][k]for p in range(6))for k in range(5)])
 V=W
# Hermitian gamma basis coefficients real by k->-k; preserve the formal
# outward bounds. Exact dyadic JSON uses mpmath's internal sign,mantissa,exp.
out=[]; wmax=iv.mpf(0)
for v in V:
 row=[]
 for z in v:
  assert z.imag.a<=0<=z.imag.b
  assert z.real.delta.b<iv.mpf('1e-40')
  wmax=max(wmax,z.real.delta.b)
  row.append(z.real._mpi_)
 out.append(row)
print('1296 native AP kernel entries x5; max rigorous width',wmax)
Path('e07_kl_wide_x_sphere_massm2n_fourier.json').write_text(json.dumps(dict(pins=pins,scope='directed authentic AP m0 exact reduced free Green kernel, not signed cofactor',dimensions=(6,6,6,6), basis='I then gamma mu; left row/site minus right column/site; temporal lift crosses by -1',values=out))+'\n')
