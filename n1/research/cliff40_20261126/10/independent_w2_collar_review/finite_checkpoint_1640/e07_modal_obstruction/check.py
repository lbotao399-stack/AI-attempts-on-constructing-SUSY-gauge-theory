from pathlib import Path
from itertools import combinations
import hashlib,json,numpy as np,sys
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature
xyz,fw,bw=geometry(6)
S=set()
touch=0
for x in range(216):
    for i,j in combinations((1,2,3),2):
        P=frozenset(((x,i),(int(fw[x,i]),j),(int(fw[x,j]),i),(x,j)))
        assert len(P)==4 and P not in S
        S.add(P)
        touch+=(0,1) in P
assert len(S)==648 and touch==4
U=np.zeros((6**4,4,4)); U[:,:,0]=1
F,_=curvature(U,(xyz,fw,bw)); assert not np.any(F[:,3:])
U[0,1,0]=-1
F,_=curvature(U,(xyz,fw,bw)); assert not np.any(F[:,3:])
M=np.array([[1,-1],[-1,1]])
assert np.linalg.eigvalsh(M).tolist()==[0,2] and M.sum()==0 and np.trace(M)==2
print(json.dumps(dict(status='PASS',center_characters=648,plaquettes_per_link=4,log_weight_ratio_cap=8*2*touch,
    flat_and_center_flip_B_zero=True,adjacent_normalized_margin=False),indent=2))
