from fractions import Fraction as F
from pathlib import Path
import hashlib,sys,json
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry
xyz,fw,bw=geometry(6)
cycles=[]; edge_set=set(); owner={}
for x in range(216):
    _,i,j,k=map(int,xyz[x])
    if i%2 or j%2:continue
    a,b,c=x,int(fw[x,1]),int(fw[x,2])
    d=int(fw[b,2]); assert d==fw[c,1]
    P=[(a,1),(b,2),(c,1),(a,2)]
    for vi in (a,b,c,d):
        assert vi not in owner
        owner[vi]=len(cycles)
    cycles.append(P);edge_set.update(P)
assert len(cycles)==54 and len(owner)==216 and len(edge_set)==216
parent=list(range(54))
def find(a):
    while parent[a]!=a:a=parent[a]
    return a
bridges=[]
for x in range(216):
    for mu in (1,2,3):
        y=fw[x,mu];a=find(owner[x]);b=find(owner[y])
        if a!=b:
            parent[a]=b;bridges.append((x,mu))
assert len(bridges)==53 and not (set(bridges)&edge_set)
assert 648-(216+53)==379
S6=1+4*F(819,1000)**6+9*F(59,100)**6
assert S6**379*F(43,100)**648>F(1,10**82)
print(json.dumps(dict(status='PASS',gauge_spatial_verts=216,links=648,tree_bound_exponent=433,
    exact_native_cactus_cycles_4=54,bridges=53,cactus_bound='S6^379 S24^54',
    lower_of_this_upper_over_Zs6='>1e-82',needed_from_prior_zeta='1e-106',
    true_interleaved_upper_certified=False,actual_ABS_sign=False),indent=2))
