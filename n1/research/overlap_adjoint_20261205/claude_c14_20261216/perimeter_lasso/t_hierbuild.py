import numpy as np, sys
sys.path.insert(0,'.')
from lasso import *
ell=9; mu=2
J=avg_current(ell,mu,'hier',2)
shp=[ell]*4; shp[mu]=2*ell
K=[np.zeros(shp) for _ in range(4)]
y=np.indices([ell]*4).reshape(4,-1).T
segs=lasso_segments(y,mu,ell,runs_hier(y,2))
for (a,s,L,g) in segs:
  for i in range(y.shape[0]):
    for m in range(int(L[i])):
      p=s[i].copy(); p[a]+=m
      K[a][tuple(p)]+=g/ell**4
print('max |J_builder - J_explicit| =', max(np.abs(J[n]-K[n]).max() for n in range(4)))
