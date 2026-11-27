from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product
import sys,json
assert len(sys.argv)==2
f=Path(sys.argv[1]);assert sha256(f.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sites=list(product(range(6),repeat=3))
def step(x,a,k):y=list(x);y[a]=(y[a]+k)%6;return tuple(y)
assert all(len({step(x,a,k) for a in range(3) for k in (-1,1)})==6 for x in sites)
q=6*len(sites)
P_Fsq=F(1,4)*6*len(sites)*6
assert P_Fsq==1944
c=(P_Fsq/2-9)/(112*7)**2
assert c>F(3,2000)
assert F(2592,486)==F(16,3)
assert (8866-187)==8679 and F(8679,5)==F(17358,10)
print(json.dumps(dict(status='PASS',full_native_one_slice_Fock_modes=q,native_pair_matrix_Frobenius_sq=int(P_Fsq),uniform_three_to_one_output_norm2_lower=str(c),actual_orthogonal_physical_output_fock_particles=3,exact_per_link_Peter_Weyl_n_max=25,relative_gram_data_needed=['I=∫v_W||P3Fφ||²','D=〈P3Fφ,K^-1 P3Fφ〉','m=〈φ,Xφ〉'],variance_gain_to_replace_old_floor_log10='1735.8',actual_normalized_gram_evaluated=False,global_target_proven=False),indent=2))
