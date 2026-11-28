import itertools
import json
import numpy as np
from hashlib import sha256
from pathlib import Path
from math import comb
S=Path('../legacy/ward_sample.py')
assert sha256(S.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
g={}
txt=S.read_text();exec(txt[txt.index('def spin()'):txt.index('\nGAMMA =')],{'np':np},g)
G=g['spin']()
Z=np.eye(4,dtype=complex)
cs=[]
for a,b in itertools.combinations(range(4),2):
 c=G[a]@G[b]
 if np.array_equal(c.T,-c) and all(np.array_equal(x.T@c,-c@x) for x in G):
  cs.append((a,b,c))
assert len(cs)==1
a,b,C=cs[0]
d=np.eye(3,dtype=complex)
# e^(2i theta) weights for adjoint rotating about x-axis.
P=np.array([[0,0,0],[0,1,1j],[0,-1j,1]],complex)/2
Pbar=P.conj()
assert np.array_equal(P@P,P) and np.array_equal(Pbar@Pbar,Pbar) and np.array_equal(P@Pbar,np.zeros((3,3)))
Apm=[]
for axis in (0,1):
 gm,gp=(Z-G[axis])/2,(Z+G[axis])/2
 assert np.array_equal((C@gm).T,-C@gp)
 Apm.append([])
 for R in (P,Pbar,P+Pbar):
  H=np.kron(C@gm,R);Q=np.kron(C@gp,R.T)
  assert np.array_equal(Q,-H.T)
  Z12=np.zeros((12,12),complex);B=np.block([[Z12,H],[Q,Z12]])
  assert np.array_equal(B.T,-B)
  rk=4 if R is not P and R is not Pbar else 2
  assert np.linalg.matrix_rank(H)==rk and np.linalg.matrix_rank(B)==2*rk
  Apm[-1].append(2*rk)
# Recheck skew Pf Schur sign and marked-source derivative on exact small anchors.
from fractions import Fraction as F
def pf(a):
 if not a:return F(1)
 return sum((-1)**(j+1)*a[0][j]*pf([[a[k][l] for l in range(len(a)) if l not in (0,j)] for k in range(1,len(a)) if k!=j]) for j in range(1,len(a)))
def jj(x):return [[F(0),F(x)],[-F(x),F(0)]]
K=jj(3);U=jj(5);w=[[K[i][j]+U[i][j] for j in range(2)]for i in range(2)]
assert pf(w)==pf(K)*pf(jj(-F(1,3)-F(1,5)))/pf(jj(-F(1,5)))
# literal u^t A^-1 v=-1/3 for u=e0, v=e1, Pf(A)=3.
# Update v u^t-u v^t = -J; exact derivative -1 with right sign.
assert pf(jj(3-1))-pf(jj(3))==-1
def A(d,k):return sum(d-abs(k)-2*i+1 for i in range((d-abs(k))//2+1))
def W(k,d0=5,remove_source_centre=True):
 return sum((A(d0,i)-(1 if i==0 and remove_source_centre else 0))*A(4,j)*A(4,k-i-j)
            for i in range(-d0,d0+1) for j in range(-4,5))
m=[W(k)-W(k+1) for k in range(5)]
D=sum(m)
assert m==[356,967,1335,1437,1305] and D==5400
print(json.dumps(dict(status='NATIVE_60_PORT_BORDERED_COFACTOR_RESIDUAL_AND_FIXED_H_SPIN_CAP_NOT_MARKED_SIGN',
 charge_C_gamma_pair=[a,b],charge_C_exact_integer_gamma_identity=True,
 exact_rank_per_link=[4,4,8],rank_fixtures_for_temporal_h_and_spatial_r=Apm,
 fixed_axis_h_Laurent_exponents=list(range(-2,3)),
 unrestricted_fixed_noncentral_h_U1_dimension=W(0,remove_source_centre=False),
 physical_q_center_zero_reduced_U1_dimension=W(0),
 exact_native_fixed_h_spin_multiplicities=m,spin_greater_than_4_removed=W(5),
 algebraic_sufficient_distinct_fixed_h_rows=D,
 algebraic_shared_base36_factors_all_13_h=D,
 r_h_combined_active_skew_dimension_at_most=16,
 r_exact_nodes=36,
 per_h_small_pf_cofactor_reduced_reads_upper=D*36,
 separate_13h_small_pf_cofactor_reduced_reads_upper=13*D*36,
 shared_13h_via_five_exact_h_angle_DFT_reads_upper=5*D*36,
 h_DFT_unit_root_deck_angles='theta=pi*j/5, j=0,1,2,3,4',
 warning='Existence of unisolvent evaluation nodes, not a conditioned/selected fit; no native mark solved')))
