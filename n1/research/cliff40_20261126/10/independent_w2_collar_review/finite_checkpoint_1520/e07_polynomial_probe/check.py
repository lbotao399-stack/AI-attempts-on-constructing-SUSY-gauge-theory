from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import hashlib,itertools,json,numpy as np,sys
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'ward_sample.py').read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(p))
from ward_sample import BIVECTOR
from wilson_gauge import geometry
G=geometry(6); coord,fw,bw=G
for x in (0,5,215):
    assert coord[x][0]==0
    leafs=[]
    for i,j in combinations((1,2,3),2):
        path=[(i,+1),(j,+1),(i,-1),(j,-1)]
        for k in range(4):
            s=x; links=set()
            for axis,sgn in path[k:]+path[:k]:
                if sgn==-1:s=int(bw[s,axis])
                links.add((s,axis))
                if sgn==1:s=int(fw[s,axis])
            assert s==x and len(links)==4
            leafs.append(links)
    assert len(leafs)==12 and all(a-b and b-a for a,b in combinations(leafs,2))
for L in BIVECTOR[3:]:
    assert np.all(L[2:,:2]==0)
    assert np.vdot(L[2,2:],L[2,2:])==1
v=216*3*3*F(4,4*4)
assert v==486
print(json.dumps(dict(status='PASS',fixed_Ns=6,distinct_leaf_supports=12,probe_norm_squared=str(v),coefficient=str(v/4**12),scope='geometry and exact leading coefficient; no measure run'),indent=2))
