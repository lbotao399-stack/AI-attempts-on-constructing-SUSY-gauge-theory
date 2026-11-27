from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import numpy as np,hashlib,sys,json
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry
from ward_sample import BIVECTOR
xyz,fw,bw=geometry(6)
for x in range(216):
    nb=[int(j) for i in range(1,4) for j in (fw[x,i],bw[x,i])]
    assert len(set(nb))==6 and all(sum(xyz[y])%2!=sum(xyz[x])%2 for y in nb)
for r in range(4):
    rows=BIVECTOR[3:,r,:]
    assert np.array_equal((rows@rows.conj().T).real,np.eye(3))
for i,j in combinations((1,2,3),2):
    steps=[(i,1),(j,1),(i,-1),(j,-1)]
    leaves=[]
    for k in range(4):
        x=0; L=set()
        for d,sgn in steps[k:]+steps[:k]:
            if sgn==-1:x=int(bw[x,d])
            L.add((x,d))
            if sgn==1:x=int(fw[x,d])
        leaves.append(L)
    assert leaves[0]-set.union(*leaves[1:])
assert 1-9*F(251,1000)**2>F(43,100)
assert F(43,100)**108>F(1,10**40)
assert F(4,5)**4*F(1,8)/4>F(1,100)
X=np.array([[3,1,1],[1,3,0],[1,0,3]])
assert [round(np.linalg.det(X[:i,:i])) for i in (1,2,3)]==[3,8,21]
D=(X@X@X)[:2,:2]-np.linalg.matrix_power(X[:2,:2],3)
x=np.array([-1,10]);assert int(x@D@x)==-11
print(json.dumps(dict(status='PASS',q=1296,bipartite_native_trace_H2=6*1296,pointwise_det_exponent=108,
    actual_first_moment_over_scalar_spatial_normalizer_lower='1e-74',
    cubic_compression_counterexample_quadratic=-11,thermal_participation_certified=False),indent=2))
