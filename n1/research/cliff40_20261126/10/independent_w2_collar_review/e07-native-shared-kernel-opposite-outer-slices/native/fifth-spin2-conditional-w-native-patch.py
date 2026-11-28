"""Rigorous joint q/s chord patch around actual conditional calculation."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import comb
import json
def load(f,h=None):
 p=Path(f);assert h is None or sha256(p.read_bytes()).hexdigest()==h
 return json.loads(p.read_text())
ke=load('fifth-spin2-full-kernel.json','855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7')
c=list(map(F,ke['exact_degree60_coefficients_in_order']));tail=F(ke['exact_degree60_raw_error_upper'])
def bern(co):
 n=len(co)-1
 gg=[sum(co[k]*comb(k,j)*2**j*(-1)**(k-j)for k in range(j,n+1))for j in range(n+1)]
 return [sum(gg[j]*F(comb(k,j),comb(n,j))for j in range(k+1))for k in range(n+1)]
def halve(q):
 L=[q[0]];R=[q[-1]]
 while len(q)>1:
  q=[(a+b)/2 for a,b in zip(q,q[1:])]
  L.append(q[0]);R.append(q[-1])
 return L,R[::-1]
def pieces(q,n):
 return [q] if not n else [e for a in halve(q) for e in pieces(a,n-1)]
pr=pieces(bern(c[2:]),4); mn=min(min(q)for q in pr);assert mn>0
dv=pieces(bern([i*c[i]for i in range(1,len(c))]),4)
mx=max(max(abs(v)for v in q)for q in dv)
A=F(234,10000);J=F(5148,10000)
# Exact conditional datum from the positive W rule, then add c0,c1 in absolute.
w=load('fifth-spin2-conditional-w-pressure.json','a3ea09a3d29d162429b28b36ce46970c53168c175cda9d380e7ce57e7b8eda8f')
M=F(w['weights']['0,0']['interval'][1])+abs(c[0])+abs(c[1])
D=(5*J+20*A)*M+10*A*mx
p=Path('fifth-spin2-conditional-w-native-final.json')
j=load(str(p))
assert j['status']=='ORIGINAL_FIXED_QS_CONDITIONAL_ACTUAL_RAW_NATIVE_REMAINDER' and j['actual_geometries']==104832
start=F(j['complete_degree60']['exact'][0])
for k in range(25,70):
 d=F(1,2**k);lo=start-d*D-tail
 if d<=F(1,1000) and lo>start/2:break
else:raise ValueError
print(json.dumps(dict(status='TRUE_QS_INDEPENDENT_CHORD_TUBE_SAME_W_CONDITIONAL_SIGN_ONLY',
 verified_parent_sha=sha256(p.read_bytes()).hexdigest(),pressure_remainder_divide_t_squared_lower_display=float(mn),
 kernel_derivative_Bernstein_upper_display=float(mx),actual_center_abs_kernel_moment_upper_display=float(M),
 Lipschitz_bound_display=float(D),independent_chord_radius_exact=str(d),conditional_true_signed_lower_exact=str(lo),conditional_true_signed_lower_display=float(lo),
 Haar_joint_patch_lower_exact=str(d**6/400),Haar_joint_patch_lower_display=float(d**6/400),whole_outer_positive_not_inferred=True)))
