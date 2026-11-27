from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import importlib.util,json,sys
g,s=map(Path,sys.argv[1:])
assert sha256(g.read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
assert sha256(s.read_bytes()).hexdigest()=='f8b1f3ffefe3f534598ea785ce1c17c519b200656bc679f85c2bfb200dc111a7'
sp=importlib.util.spec_from_file_location('native_wilson_gauge',g); wg=importlib.util.module_from_spec(sp);sp.loader.exec_module(wg)
import numpy as np
N=6;geo=wg.geometry(N); x,forward,backward=geo; site=np.arange(N**4)
U=np.zeros((N**4,4,4));U[:,:,0]=1
U[0,2]=[0,0,0,1]
pl=wg.walk(U,forward,backward,site,[(2,1),(3,1),(2,-1),(3,-1)])[:,0]-1
slice_sums=[int(pl[(x[:,0]==0)&(x[:,1]==j)].sum()) for j in range(6)]
assert slice_sums==[-2,0,0,0,0,0]
Fcl,_=wg.curvature(U,geo)
assert np.count_nonzero(Fcl[(x[:,0]==0),3:,:])>0
# Fourier phases don't need floating evaluation: only coefficient j=0 survives.
assert all(z==0 for z in slice_sums[1:])
for w in [(1,2,3,4),(0,0,3,3),(3,3,0,0)]: 
 w0,w1,w2,w3=map(F,w)
 n0=sum(w);n1=w0+w1/2-w2/2-w3;n2=w0+w3-w1/2-w2/2;n3=w0-w1+w2-w3
 assert n1==3*w0-n2-(n0+n3)/2
print(json.dumps(dict(status='PASS',native_selected_yz_plaquette_slice_deficit=slice_sums,all_six_spatial_fourier_witness_values=[-2]*6,nonflat_native_magnetic_clover_nonzero=True,complete_BB_numerator_still_unresolved=True),indent=2))
