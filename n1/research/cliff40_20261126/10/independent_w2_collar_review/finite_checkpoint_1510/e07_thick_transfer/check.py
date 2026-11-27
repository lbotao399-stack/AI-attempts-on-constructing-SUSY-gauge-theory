from pathlib import Path
import sys,hashlib,json,numpy as np
sys.dont_write_bytecode=True
p=Path(sys.argv[1]);h=hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()
assert h=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature
from ward_sample import GAMMA
geo=geometry(6);t=geo[0][:,0]
U=np.zeros((6**4,4,4));U[:,:,0]=1
U[t==4,1]=[3/5,0,0,4/5]
F,_=curvature(U,geo)
assert np.max(abs(F[:,3:]))==0
assert np.max(abs(F[t==2]))==0
assert np.max(abs(F[t==3,0,2]-4/5))<1e-15
j2mat=-F[t==3,0,2][0]*(GAMMA[0]@GAMMA[1]@GAMMA[0])
assert abs(j2mat[0]).sum()>0
print(json.dumps(dict(status='PASS',curvature_source=h,all_B_zero=True,F01_t3_color3=float(F[t==3,0,2][0]),J2_norm=float(np.linalg.norm(j2mat,2)),J3_norm=0.,scope='deterministic operator obstruction, no solver or ensemble'),indent=2))
