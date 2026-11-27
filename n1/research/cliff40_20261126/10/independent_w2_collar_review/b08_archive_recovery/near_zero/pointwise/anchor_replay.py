from pathlib import Path
import sys,hashlib,json,math
from fractions import Fraction as F
import numpy as np
p=Path(sys.argv[1]);sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature
from ward_sample import shifts,form,hop,projections,G5
from hermitian import factor_solve
u=np.load(p/'start-700050.npy',allow_pickle=False)
assert hashlib.sha256(np.ascontiguousarray(u,dtype='<f8').tobytes()).hexdigest()=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
g=geometry(6); w,r=shifts(u,g); f,_=curvature(u,g)
h=1/5184;m0=-h; I=np.eye(12).reshape((4,3,12))
props=[];vals=[];norms=[];res=[]
for m in (-2*h,m0,0):
 H,even=form(g,w,r,m)
 rhs=np.zeros((len(H),12),dtype=complex,order='F')
 assert even[0]==0
 rhs[:12]=np.kron(G5,np.eye(3))
 inv,neg,logd,piv=factor_solve(H,rhs)
 odd=g[0].sum(axis=1)%2==1
 prop=np.zeros((len(g[0]),4,3,12),complex)
 prop[even]=inv.reshape(-1,4,3,12)
 prop[odd]=-hop(prop,w,r)[odd]
 prop[even]*=4+m
 e=(4+m)*prop+hop(prop,w,r);e[0]-=I
 ferr=np.linalg.norm(e.ravel())
 nrm=np.linalg.norm(prop.ravel())
 vals.append(projections(f,prop,g,0)[2].tolist())
 props.append(prop);res.append(float(ferr));norms.append(float(nrm));print(m,ferr,nrm,vals[-1],flush=True)
a,b,c=props
k2=(a+c-2*b)/(2*h*h);kn=float(np.linalg.norm(k2.ravel()))
np.savez_compressed('anchors.npz',minus=a,center=b,plus=c)
out=dict(marks=vals,residual=res,prop_norm=norms,P2_fro=kn,max_abs_prop=float(max(np.abs(t).max() for t in props)),link_max_deviation=float(np.max(np.abs(np.sum(u*u,axis=-1)-1))))
print(json.dumps(out))
Path('output.json').write_text(json.dumps(out,indent=2))

