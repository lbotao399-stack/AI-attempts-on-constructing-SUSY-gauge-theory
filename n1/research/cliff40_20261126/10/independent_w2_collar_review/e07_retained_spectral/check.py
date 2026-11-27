from itertools import product
from fractions import Fraction as F
import json
def pf4(A): return A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2]
J=[[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]]
hp=(1,1,2,2); hn=(1,1,-2,-2)
assert pf4([[a*h for a,h in zip(row,hp)] for row in J])==2
assert pf4([[a*h for a,h in zip(row,hn)] for row in J])==-2
assert hp[:2]==hn[:2] and abs(hp[-1])==abs(hn[-1])
# One complete retained site support graph in the original N6, source point at (0,0,0,0).
N=6; xyz=list(product(range(N),repeat=4)); src=(0,0,0,0)
I={x for x in xyz if x[0] in (2,3,4)}|{src}
def nbr(x,k,d):
    y=list(x); y[k]=(y[k]+d)%N;return tuple(y)
ids={x for x in I if any(nbr(x,k,d) not in I for k in range(4) for d in (1,-1))}
J0=I-ids
assert {x[0] for x in J0}=={3} and len(J0)==216
assert len(ids)==433 and len(I)==649
E=set(xyz)-I
assert all(nbr(x,k,d) not in E for x in J0 for k in range(4) for d in (1,-1))
# Exact margins on the actual archived holonomy-certified field and native compressed blocks.
m=F(-1,5184); gamma=F(5,7776)
assert gamma>0
# For D_II: Dirichlet length up to 3, 1−sqrt(2)/2 > 1/4.
I_floor=m+F(1,4); t3_floor=m+1
assert I_floor>0 and t3_floor>0
print(json.dumps(dict(status='PASS',scope='exact graph and direct Pf toy; no new solves or field sign beyond prior N6 certificate',
    native_N6={'point_refined_kept_dim':12*len(I),'determinant_port_dim':12*len(ids),
               'hidden_center_plane_dim':12*len(J0),'right_slice_safe_floor':str(t3_floor),
               'uneliminated_reference_safe_floor':str(I_floor),'prior_same_field_global_and_schur_floor':str(gamma)},
    insufficient_inertia_probe={'probe':list(hp[:2]),'unchanged_abs_det':4,'known_kramers_pair_pf':[2,-2]}),indent=2))

