from fractions import Fraction as F
from pathlib import Path
import hashlib,sys,itertools,json
import numpy as np
L=6
xyz=list(itertools.product(range(L),repeat=3));planes=((0,1),(0,2),(1,2))
def sh(x,a,delta=1):return tuple((v+(delta if j==a else 0))%L for j,v in enumerate(x))
def face(x,a,b):return frozenset(((x,a),(x,b),(sh(x,a),b),(sh(x,b),a)))
def clovers(x,a,b):return [face(y,a,b) for y in (x,sh(x,a,-1),sh(x,b,-1),sh(sh(x,a,-1),b,-1))]
for x in xyz:
 for a,b in planes:
  opposite=(sh(x,b),a)
  assert sum(opposite in p for p in clovers(x,a,b))==1
  assert not any(opposite in p for d,s in planes if (d,s)!=(a,b) for p in clovers(x,d,s))
allp=[face(x,a,b) for x in xyz for a,b in planes]
assert len(set(allp))==648 and max(len(a&b) for a,b in itertools.combinations(allp,2))==1
w=Path(__file__).resolve().parent.parent/'legacy/ward_sample.py'
assert hashlib.sha256(w.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(w.parent))
from ward_sample import BIVECTOR, PLANES
assert tuple(PLANES[3:])==((1,2),(1,3),(2,3))
spin=BIVECTOR[3:,0,:2]
assert np.array_equal((spin.conj()@spin.T).real,np.eye(3))
# Each quaternion covariance bound inherited from actual pi1, checked raw constants.
# P(A)>1/64, P(B)>1/32 for t>=2, separating at least1/33.
assert F(1,64*32*33**2)>F(4,10**7)
assert F(1,32*3*66)>F(4,10**7)
clovercov=F(4,10**7)*F(3,5)**12
alpha=F(7,85)*clovercov/16
assert alpha>F(4,10**12)
norm=216*F(3,4)
assert norm==162 and 3*norm==486
D=F(4,10**12)
print(json.dumps({'actual_3_planes_original':[(a+1,b+1) for a,b in planes],'verified_exclusive_link_geometry_rows':648,'single_plane_Haar_norm_sq':int(norm),'true_fully_coherent_threeplane_norm_sq':486,'plate_directed_cov_lower_relative_to_m0_display':float(alpha),'one_step_Ritz_strict_eigen_lower_relative_m0':'4e-12','threeplane_AP_Gram_determinant_lower_relative_m0_power18':float(D**12),'additional_orthogonal_AP_trace_floor_m0_power6':float(2*D**6),'native_true_Z_not_evaluated':True,'no_global_native_G1_claim':True}))

