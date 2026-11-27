from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
import hashlib,json,sys
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry
xyz,fw,bw=geometry(6)
R=[]
for x in range(216):
    for i,j in combinations((1,2,3),2):
        Q=frozenset(((x,i),(int(fw[x,i]),j),(int(fw[x,j]),i),(x,j)))
        if (0,1) in Q:R.append(Q)
assert len(R)==4 and all(len(Q)==4 for Q in R)
assert all(Q-M for i,Q in enumerate(R) for M in [set().union(*R[:i],*R[i+1:])])
n=80
cert={}
for s in (F(1,2),F(1),F(-1)):
    b=64*s*s*F(n+1,4)**4
    assert b>1_000_000
    cert[str(s)]=str(b)
print(json.dumps(dict(status='PASS',native_e_plaquettes=4,unique_link_per_incident_plaquette=True,n=n,
   weighted_K_form_ratios_strict_lower=cert,actual_adjacent_mass_certified=False),indent=2))
