from hashlib import sha256
from fractions import Fraction as F
from pathlib import Path
import json
read=lambda f:json.loads(Path(f).read_text())
q=lambda x:F(str(x))
p=[f'e07_kl_mass_second_scope_caps_{i}.json'for i in range(6)]
m=F(1,41472); d0=F('2.73'); d=d0/(1-d0*m)
S=F('.001');C=F(26)
G0=F('5.1')/(1-d0*m)
# Actual selected column mass interval extents from exact resolvent.
DH=[m*d*G0,m*2*d*d*G0,m*6*d**3*G0]
R=[read(f)for f in p]
for i,r in enumerate(R):
 assert r['case']==i and F(r['H_error'])<F('7e-13') and F(r['Ht_error'])<F('3e-12') and F(r['Htt_error'])<F('2e-11')
 assert q(r['Hnorm_f'])+F('1e-8')<F('5.1')
 for key,x in [('ZF','.354'),('ZtF','.384'),('ZttF','.800'),('Bf','.000137'),('Btf','.000032'),('BttF','.000050')]:
  assert q(r[key])+F('1e-8')<F(x),(i,key,r[key],x)
 for pair,ys,gs in zip(r['Y_and_base_g'],('.095','.071','.264'),('1e-8','1e-6','1e-5')):
  assert q(pair[0])+F('1e-8')<F(ys),(i,pair,ys)
  assert q(pair[1])+F('2e-10')<F(gs),(i,pair,gs)
 assert F('.18')<q(r['linear_trace_range'][0])-F('1e-6')<q(r['linear_trace_range'][1])+F('1e-6')<F('.71')
 assert abs(q(r['defect_log_tangent']))+F('1e-8')<F('.0001')
Z=[F(x)+dx for x,dx in zip(('.354','.384','.800'),DH)]
B=[F(x)+S*dx for x,dx in zip(('.000137','.000032','.000050'),DH)]
Y=[F(x)+C*dx for x,dx in zip(('.095','.071','.264'),DH)]
G=[F(x)+2*C*S*dx for x,dx in zip(('1e-8','1e-6','1e-5'),DH)]
j=F('.79');assert 1-2*(F('.104')+DH[0])>j
a=1/j
X=2*a*B[0]
Xm=a*(2*B[1]+2*Z[1]*X)
Xmm=a*(2*B[2]+2*Z[2]*X+4*Z[1]*Xm)
f=G[0]+2*Y[0]*X
fm=G[1]+2*(Y[1]*X+Y[0]*Xm)
fmm=G[2]+2*(Y[2]*X+2*Y[1]*Xm+Y[0]*Xmm)
# Derivative of actual finite rank defect factor, on its positive branch.
ep=F('.04');g=1-ep*d
Ld2=4*(2*ep*d**3/g+(ep*d*d/g)**2)
d0l=F('.0001')+m*Ld2
# E and w not quadrature-sampled for this curvature guard. Use full
# continuum e/w via actual operator/Frobenius estimates, retaining finite
# original p/r/k/l positive rules (these geometric factors never read e/w).
# No use of sampled tr(E Γ_m) maxima; reference t5 defect remains.
l1rad=d0l+10*a*Z[1]
# ∥E∥F ≤sqrt(96)*2<20; ∥J^-1 EΓ_m∥F ≤2 A∥Γ_m∥F.
l2=F(1,2)*(20*a*Z[2]+(2*a*Z[1])**2)+Ld2
h=F('.0064407164864')
# all with actual covariances bounded using a centered range, not separability
parts=[h*fmm, 2*h*fm*l1rad, h*f*l2,2*h*f*l1rad**2]
M2=sum(parts)
center=read('e07_full_kl_same_law_gate.json')
z=-F(center['ratio'][1])
required=z/m-M2*m/2
assert required>0 and M2<z/(m*m)
lo0,hi0=map(F,center['ratio'])
eps_even=M2*m*m/2
even=(lo0-eps_even,hi0+eps_even)
msafe=F('8e-8')
sabs=F(read('e07_kl_six_scope_mass_slope_gate.json')['Rprime_Linf_abs'])
isafe=(lo0-sabs*msafe-M2*msafe**2/2,hi0+sabs*msafe+M2*msafe**2/2)
assert even[-1]<0 and isafe[-1]<0
print('target whole native curvature cap and components',float(M2),*[float(x)for x in parts])
print('target even mean and improved individual tiny range:',list(map(float,even)),float(msafe),list(map(float,isafe)))
print('target native remaining needed Rprime abs',float(required),'curvature contributes',float(M2*m*m/2))
out=dict(scope='whole original six frozen fibers with full e,p,r,k,l and actual w cap, same uncut original positive law',target_radius=str(m),original_g_mm_abs=str(fmm),relative_ell_mm_abs=str(l2),Rsecond_abs=str(M2),Rsecond_parts=list(map(str,parts)),remaining_need_Rprime_abs=str(required),target_individual_mass_sign_NOT_YET=True,target_symmetric_mean_enclosure=list(map(str,even)),improved_individual_tiny_radius=str(msafe),improved_individual_tiny_range=list(map(str,isafe)),input_sha256={f:sha256(Path(f).read_bytes()).hexdigest()for f in p})
Path('e07_kl_mass_target_curvature_continuous_e.json').write_text(json.dumps(out,indent=2))
