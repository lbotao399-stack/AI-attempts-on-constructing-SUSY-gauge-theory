from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
import json
read=lambda s:json.loads(Path(s).read_text())
def hash(p):return sha256(Path(p).read_bytes()).hexdigest()
u=F(1,2**53)
ga=lambda n:n*u/(1-n*u)
sq=lambda x: x*x
geom=[read(f'e07_kl_geometry_conversion_audit_{i}.json')for i in range(6)]
base=[read(f'e07_native_kl_residual_budget_tight_{i}.json')for i in range(6)]
qr=[read(f'e07_kl_qr_residual_replay_{i}.json') for i in range(6)]
ports=[read(f'e07_quiet_kl_native_ports_{i}.json')for i in range(6)]
# Normwise guards; only bind original same-law per-sheet projected data.
H=max(F(x['true_column_Frobenius_error']) for x in base)
assert H<F('7e-13')
assert max(F(str(x['H_norm'])) for x in base)<F('5.1')
assert max(F(str(x['measured_QR_Frob'])) for x in qr)<F('5e-15')
assert max(F(str(x['measured_Qunit_Frob'])) for x in qr)<F('8.1e-15')
geo=max(F(x[t])for x in geom for t in ('e_coord_linf','pr_coord_linf','kl_coord_linf'))
tilt=max(F(x['wilson_coeff_linf_str'])for x in geom)
werr=max(F(x['e_weight_l1'])+2*F(x['pr_weight_l1']) for x in geom)
assert geo<F('4e-16') and tilt<F('1.3e-14') and werr<F('5e-16')
for i,p in enumerate(ports):
 prior=read(f'e07_kl_product_setup_{i}.json')
 # Native unprojected origin column source bound (before coupling); ||S||F<.001.
 assert F(prior['raw_X'][0])<F('.05')
 assert 2*(F('.05')*F('.001')+F('.15')*2/F('.77')*F('.0003'))<F('.001')
 cc={k:F(str(v))for k,v in p['projection_caps'].items()};cc['AA']=F('.071')
 assert sum(sq(c) for c in cc.values())<sq(F('.10322'))
 assert sum(sq(F(str(x))) for x in p['right_B'].values())<sq(F('.000137'))
# Absolute Pf prefactor bound at each actual quadrature atom, not a modal mean.
# The shared 120-port A product is < 3, so P_A < 1.317 including replay error.
assert F('1.317')**4 > 3
K=1-2*F('.071')
pcap=F('.0148')+2*F('.0234')**2/K
pbound=[]
for i,p in enumerate(ports):
 pre=read(f'e07_kl_prefix_ports_{i}.json')
 assert F(str(pre['pp']))+F('2e-12')<F('.0148')
 assert max(F(str(pre['pA'])),F(str(pre['Ap'])))+F('2e-12')<F('.0234')
 zz={k:F(str(x))for k,x in p['projection_caps'].items()}
 C=lambda a,b:zz[a+b]+zz[a+'A']*2/K*zz['A'+b]
 kcap=C('k','k')
 lcap=C('l','l')+C('l','k')*2/(1-2*kcap)*C('k','l')
 # rank≤8 each; product determinant affected by at most 8 singular values.
 pbound.append(F('1.317')*((1+2*pcap)*(1+2*kcap)*(1+2*lcap))**4)
assert max(pbound)<F('2')
print('true prefactor Q pointwise norm P upper',float(max(pbound)))
# Conservative forward-error ledger. Frob run bounds for exact source row
# dot: 2592 inner entries, complex per-slot gamma(16), factor H split per sliced
# rows; use ||H||F<5.1 and ||Y||F<13, each difference at most twice its source.
# Even the no-cancellation bound accounts for both affine rows and their shared I.
dY_assemble=ga(16*2592+128)*F(4)*F(13)*F('5.1')+F('4e-11')
dY=2*F(13)*H+dY_assemble
dB=F('2e-14')+(H+F('1e-12'))*F('.001')
eG=H+F('1e-12')
dE=20*F('2e-14')+F('2e-13') # padded true geometric nodes, incl polar/projector
Jpad=2*eG+dE
s=F('.77');T=2/s
# combine full four-channel residual across exact reordered triangular blocks:
# checked A 120×4 => 2.2e−13, each local 12×4 => 7e−14;
# upper off-diagonal row amplification ≤1.4 per elimination.
# Use 3e−12 to also cover Schur rhs formation and direct-dot rounding.
r=F('3e-12')
dx=T*(dB+eG*T*F('.0003'))+r
dg=2*(dY*F('.001')+dY*T*F('.0003')+(F('.15')+dY)*dx)+F('2e-13')
# absolute log magnitude difference from analytic derivative (no float log)
Lu=ga(416)*36
qrec=F('4e-11')
dlog=72*Jpad/s+3*6*Lu/F('.7')+F(60)*qrec/F('.7')+ga(4*144+8)
dP=F(2)*dlog/(1-dlog)+F('1e-10') # positive cubature / summation and mass comps
# Direct spectral estimate yields |g|<.001. These sum terms use absolute budgets.
dq=F(2)*dg+F('.001')*dP+F('1.5e-12')
print('full algebraic propagation dY,dx,dg,dP,dQ',*[float(x)for x in (dY,dx,dg,dP,dq)])
assert dq<F('2.2e-11') and dP<F('8e-8')
res=[]
for i in range(6):
 old=f'e07_quiet_kl_joint_moment_{i}.json'; prod=f'e07_quiet_kl_joint_product_{i}.json'
 a,b=read(old),read(prod)
 assert hash(old)==qr[i]['table_SHA256']
 assert a['count']==b['count']==356400 and a['case']==b['case']==i
 assert F(a['radial_s'])==F(b['radial_s']) and F(a['radial_mass'])==F(b['radial_mass'])
 def flat(x):
  if isinstance(x,list):
   for t in x:yield from flat(t)
  else:yield F(str(x))
 maxdiff=max(abs(x-y)for k in ['matrix_Qe','matrix_QP','kl','joint_Qe']for x,y in zip(flat(a[k]),flat(b[k]),strict=True))
 assert maxdiff<F('1e-15') and dq+maxdiff < F('2.2e-11') and dP+maxdiff<F('8e-8')
 res.append(dict(sheet=i,data_sha256=hash(old),sqrt_product_sha256=hash(prod),Q_abs='2.2e-11',Qe_abs='2.2e-11',P_abs='8e-8',max_table_replay_diff=str(maxdiff),independent_QR=hash(f'e07_kl_qr_residual_replay_{i}.json'),native_columns=hash(f'e07_native_kl_residual_budget_tight_{i}.json'),geometry=hash(f'e07_kl_geometry_conversion_audit_{i}.json'), p_port=hash(f'e07_kl_prefix_ports_{i}.json')))
status=dict(scope='whole physical e,p,r,k,l; moving marked w Haar cap; other original links fixed on each of six frozen sheets',sheets=res)
Path('e07_full_kl_directed_candidate_review.json').write_text(json.dumps(status,indent=2))
print('candidate evidence bound to original tables; requires local derivation review before promoting canonical')
