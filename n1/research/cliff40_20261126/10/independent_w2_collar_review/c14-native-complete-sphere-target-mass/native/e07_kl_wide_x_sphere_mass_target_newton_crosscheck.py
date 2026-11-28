from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
p=Path('e07_kl_wide_x_sphere_mass_target_cubic_gate.json')
d=json.loads(p.read_text())
# Separate Newton basis on native physical m, not normalized powers m/h.
def ld(X):return tuple(map(F,X))
def sub(a,b):return (a[0]-b[1],a[1]-b[0])
def scl(a,x):return tuple(sorted(v*x for v in a))
def A(a):return max(map(abs,a))
h=F('2e-9');T=F(1,41472)
r=[ld(x)for x in d['native_raw_intervals']]
V=[r[i]for i in (1,0,2,3)]
X=[j*h for j in (0,-1,1,2)]
table=[V]
for k in range(1,len(V)):
 Y=table[-1]
 table.append([scl(sub(Y[i+1],Y[i]),1/(X[i+k]-X[i]))for i in range(len(V)-k)])
coef=[n[0]for n in table]
terms=[A(coef[1])*T,A(coef[2])*T*(T+h),A(coef[3])*T*(T+h)**2]
q=Path('e07_kl_wide_x_sphere_mass_target_real_guard.json')
g=json.loads(q.read_text())
M=F(g['complex_F_upper']);C=F(g['complex_disk'])
# Newton divided-difference remainder uses same fourth derivative and
# exactly these four node disparities physically.
err=M/(C-T)**4*T*(T+h)**2*(T+2*h)
pad=F(d['opened_pad'])
lower=coef[0][0]-sum(terms)-err-pad
assert lower>0
ratio=lower*4900/9
assert ratio>0
print('independent physical Newton coefficients',[[float(x)for x in a]for a in coef])
print('separate variation terms',*[float(x)for x in terms], 'fourth remainder',float(err))
print('whole target true opened lower',float(lower),'original repaired lower',float(ratio))
out=dict(scope='independent physical Newton exact rational complete sphere true original target mass; same capped matching nonp only',target=str(T),coeff=[[str(x)for x in a]for a in coef],charges=[str(x)for x in terms],remainder=str(err),wide_opened_raw_lower=str(lower),same_law_ratio_lower=str(ratio),inputs={k.name:sha256(k.read_bytes()).hexdigest()for k in (p,q)})
Path('e07_kl_wide_x_sphere_mass_target_newton_crosscheck.json').write_text(json.dumps(out,indent=2)+'\n')
