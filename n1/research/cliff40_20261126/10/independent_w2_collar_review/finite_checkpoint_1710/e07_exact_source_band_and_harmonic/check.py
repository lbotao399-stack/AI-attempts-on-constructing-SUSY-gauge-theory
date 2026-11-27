from fractions import Fraction as F
from math import factorial
from itertools import combinations
from pathlib import Path
import hashlib,sys,json
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p))
from wilson_gauge import geometry
xyz,fw,bw=geometry(6)
Q=set()
for x in range(216):
    for i,j in combinations((1,2,3),2):
        L=frozenset(((x,i),(int(fw[x,i]),j),(int(fw[x,j]),i),(x,j)))
        assert len(L)==4
        Q.add(L)
assert len(Q)==648
def b(m):
    t=F(4**m,factorial(m));h=t
    for k in range(1,65):t*=F(16,k*(m+k));h+=t
    r=F(16,65*(m+65));return h,h+t*r/(1-r)
R=F(125,22)
for n in range(21):
    m=n+1
    lo,hi=b(m); l,h=b(m+1)
    assert h<lo and hi/l<=R
    assert (F(n+2)+F(16,n+2))/4 <=R
fac=648*16*R*R
assert fac<335000
assert max(abs(n1-n0) for n0 in range(21) for n1 in (n0-1,n0+1) if n1>=0)==1
print(json.dumps(dict(status='PASS',source_terms=len(Q),links_shifted_at_most=4,cutoff='20->21',
    conjugation_ratio=str(R),conservative_source_residual_amp=str(fac),
    actual_thermal_C_projected_norm_computed=False,actual_ABS_sign=False),indent=2))
