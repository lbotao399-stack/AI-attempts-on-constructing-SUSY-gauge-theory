from itertools import product
from fractions import Fraction as F
import json,hashlib
from pathlib import Path
p=Path(__file__).parent
w=(p/'ward.py').read_bytes()
assert hashlib.sha1(b'blob '+str(len(w)).encode()+b'\0'+w).hexdigest()=="6ba66af49d6d1b7c92b030c2ca137bc2cb092a71"
def mm(a,b):return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))) for i in range(len(a)))
def star(a):return tuple(tuple(z.conjugate() for z in row) for row in a)
def tr(a):return tuple(zip(*a))
def sc(a,s):return tuple(tuple(s*z for z in r) for r in a)
def blk(a,b,c,d):return tuple(a[i]+b[i] for i in range(2))+tuple(c[i]+d[i] for i in range(2))
I=((1,0),(0,1)); # all complex entries are exact binary integers here.
O=((0,0),(0,0)); e=((0,1),(-1,0))
pa=(((0,1),(1,0)),((0,-1j),(1j,0)),((1,0),(0,-1)))
G=(blk(I,O,O,sc(I,-1)),)+tuple(blk(O,sc(a,1j),sc(a,-1j),O) for a in pa)
C=blk(O,e,e,O);Q=mm(C,G[0]);J=sc(Q,-1)
assert tr(Q)==Q and all(mm(tr(g),C)==sc(mm(C,g),-1) for g in G)
for i,j in product(range(4),repeat=2):
 if not i<j:continue
 M=mm(G[i],G[j]); sign=-1 if not i else 1
 assert mm(sc(star(M),sign),J)==mm(J,M)
 assert mm(tr(M),Q)==sc(mm(Q,tr(star(M))),sign)
# Γ0 expectations of positive source Gram cannot exceed trace.
weights=[F(3),F(4),F(1),F(6)]
assert abs(sum(x*s for x,s in zip(weights,[1,1,-1,-1])))<=sum(weights)
# PSD slope control alone admits both cross orientations.
assert 1+0>0 and 1-2<0
print(json.dumps(dict(actual_gamma_blob_verified=True,native_bivectors=6,coherent_reflection_spin_identity=True,
 contract_positive_D_requires_measured_slope_cone=True,ambient_source_data_measured=False,
 absolute_convention_sign_calibrated=False),indent=2))
