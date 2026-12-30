import numpy as np, sys
sys.path.insert(0,'.')
from lasso import *
for kind in ['canon','hier']:
  ell=3; mu=int(sys.argv[1])
  y=np.indices([ell]*4).reshape(4,-1).T
  runs = runs_hier(y,1) if kind=='hier' else runs_canon(y)
  segs=lasso_segments(y,mu,ell,runs)
  big=[]
  for (a,s,L,g) in segs:
    for i in range(y.shape[0]):
      if L[i]>0: big.append((a,s[i:i+1],L[i:i+1],g/81.0))
  v,_,_=energy_segments(big,Tmax=400.*9,n=160)
  J=avg_current(ell,mu,kind,1)
  F,_,_,_=energy_field(J,Tmax=400.*9,n=96)
  print(kind,'mu',mu,'brute (method A, %d segs) %.6f  field (method B) %.6f'%(len(big),v[0],F))
