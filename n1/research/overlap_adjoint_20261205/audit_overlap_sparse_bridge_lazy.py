#!/usr/bin/env python3
"""Compare lazy gauge/pseudofermion MH decisions with independent dense full polynomial.
Floating regression, not an interval proof of acceptance or mixing.
"""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import importlib.util,math
from pathlib import Path
import numpy as np
from numpy.polynomial.chebyshev import chebval
p=Path(__file__).resolve().parent/'pilot_overlap_sparse_positive_bridge.py'; spec=importlib.util.spec_from_file_location('bridge',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
class FixedU:
 def __init__(self,logu):self.u=math.exp(logu)
 def uniform(self):return self.u

def dense_q(model):
 H=model.H.toarray();e,V=np.linalg.eigh(H);sc=(e**2-model.center)/model.half
 S=(V*(e*chebval(sc,model.coef)))@V.conj().T
 ch=model.geo.ch;B=(1-model.m**2)*(2*np.eye(len(ch))-ch[:,None]*S-S*ch[None,:])/4
 q,Q=np.linalg.eigh(B);assert np.max(abs(q))<model.q
 val=sum(model.coef_p[k]*q**k for k in range(1,model.pd+1));return (Q*val)@Q.conj().T
rng=np.random.default_rng(394);geo=m.Geometry((2,2,2,2));U=np.array([m.rand_r(rng,.0002) for _ in geo.lkeys]);UU=U.copy();UU[0]=m.renorm(U[0]@m.rand_r(rng,.001));
M1=m.FractionalAction(geo,geo.H(U));M2=m.FractionalAction(geo,geo.H(UU));Q1=dense_q(M1);Q2=dense_q(M2)
count=0;maxerr=0.;max_k=0
for case in range(6):
 phi=(rng.normal(size=geo.n)+1j*rng.normal(size=geo.n))/np.sqrt(2);eta=(rng.normal(size=geo.n)+1j*rng.normal(size=geo.n))/np.sqrt(2);phi2=(np.sqrt(.75)*phi+.5*eta) if case%2 else phi
 qold=np.vdot(phi,Q1@phi).real;qnew=np.vdot(phi2,Q2@phi2).real
 # Verify every lazy action interval contains the independent full value (tolerance for roundoff).
 for model,v,ref in ((M1,phi,qold),(M2,phi2,qnew)):
  a=m.LazyAction(model,v)
  for k in range(model.pd+1):
   err=abs(a.qsum-ref);assert err<=a.bound()+1e-11*(1+abs(ref)),(case,k,err,a.bound());count+=1
   if k==model.pd:maxerr=max(maxerr,err)
   else:a.advance()
 diff=qnew-qold
 logs=[-.01,-.5,-2.]
 if diff>1e-6:logs += [-diff-1e-7,-diff+1e-7]
 for logu in logs:
  accept,margin,k,j=m.accept_lazy(m.LazyAction(M1,phi),m.LazyAction(M2,phi2),FixedU(logu));assert accept==(logu<-diff);count+=1;max_k=max(max_k,k,j)
print('PASS',count,'lazy interval and decision checks; max full-action discrepancy',maxerr,'maximum lazy degree',max_k)
