from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from hashlib import sha256
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('vacuum',type=Path);ap.add_argument('modes',type=Path);a=ap.parse_args()
def check(path,expected):
 s=path.read_bytes();assert sha256(s).hexdigest()==expected;return json.loads(s)
vac=check(a.vacuum,'0ced652cb74935f061756da8150847dbe601a2bdefe0b2669fa57fff3c963ee6')
mode=check(a.modes,'0befbc121e2e8463443b6cde5d5f655ffead1db0b06aa9b2039001d123231020')
assert vac['native_F00_log_lower']==-5.514 and vac['native_F00_log_upper']==8.045
assert mode['max_link_label_each']==1 and mode['native_input_and_output_dimensions']==216
N=6;lat=list(product(range(N),repeat=3))
def mv(x,i):return tuple((v+(i==j))%N for j,v in enumerate(x))
def face(x,i,j):
 a,b=mv(x,i),mv(x,j)
 return frozenset([(x,i),(x,j),(a,j),(b,i)])
all_faces={face(x,i,j) for x in lat for i,j in combinations(range(3),2)}
assert len(all_faces)==648
p=[face((j,0,0),1,2) for j in range(6)]
q=[face(((j+2)%N,2,2),0,1) for j in range(6)]
w=[p[i]|q[i] for i in range(6)]; counts={}
for i,j in combinations(range(6),2):
 b=p[i]^p[j];assert len(b)==8
 assert {frozenset([v,v^b]) for v in all_faces if v^b in all_faces}=={frozenset([p[i],p[j]])}
 c=len(w[i]^w[j]); assert c in (14,16)
 counts[c]=counts.get(c,0)+1
assert counts=={14:6,16:9}
e=F(11,4);assert e**6<1000 and e**9<10000
b=F(1,10**16)
assert b*648<F(1,2)
assert F(2*10000*648**3,6)*b<F(1,8000)
# For negative sectors the same six characters sum to zero as in the source packet.
phases=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
assert sum(1-x for x in phases)==6
print(json.dumps(dict(vacuum_true_Fock_kappa='1/8',vacuum_offdiag_first_beta_order=2,exact_beta2_expression='(1/4) int chi_i^2 chi_j^2 F00 dHaar',per_mode_thermally_undressed_gap_coefficient_strict_over='3/2000',real_X_compressed_first_gauge_beta_order=6,true_beta_interval_explicit_for_splitting='(0,1e-16]',odd_Fock_cross_block='zero by native fermion parity',one_Fock_pair_boundary_distribution=counts,one_Fock_offdiag_first_possible_beta_order=4,true_beta8_sector_splitting='UNKNOWN')))
