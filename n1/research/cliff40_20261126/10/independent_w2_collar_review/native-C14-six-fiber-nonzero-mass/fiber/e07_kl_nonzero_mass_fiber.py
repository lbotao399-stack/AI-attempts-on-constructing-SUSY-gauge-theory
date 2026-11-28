from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
q=lambda x:F(x)
gate=Path('e07_full_kl_same_law_gate.json')
assert sha256(gate.read_bytes()).hexdigest()=='f2c9693522ac6177008cde904387e54ab8fbacbeb49f88280c75163ff5298f25'
R=json.loads(gate.read_text())
lo0,hi0=map(F,R['ratio'])
assert hi0 < 0
# Fixed four-dimensional native finite chart. Mass is a scalar identity.
m=q('5e-13')
S=q('.001'); Cf=q('26'); boundG=q('2.73'); eps=q('.04')
# Reference has no local t5 defect; common by translation + restoring AP seam.
ref=boundG/(1-m*boundG)
# Rank8 local fixed t5 defect relative to homogeneous background.
deflog=4*eps*ref**2/(1-eps*ref)
# Before 12 active p/r/e/q/... k,l updates, actual defect-base inverse.
gbase=boundG/(1-m*boundG)
# Local eta from fixed original Γ at m=0 plus mass-perturbation derivative.
jmin=1-2*q('.10322')-2*m*gbase*boundG
assert jmin>q('.77')
updlog=48*2*gbase**2/jmin
ell=deflog+updlog
# Same true pointwise native whole inverse, Woodbury:
gi=gbase+2*gbase*gbase/jmin
dg=2*Cf*S*gi**2
# Certified |g(0)|<.001 at true w centre atoms. Moving w can only
# change one directed link q = w e. dAd≤2 dw hence dD≤2e−7.
wdrift=2*Cf*S*gi**2*q('2e-7')
assert wdrift<q('.00001')
g0=q('.00101')
h=q('.0064407164864')
# density pointwise P_m/P_0 up to shared reference mass scalar,
# which cancels in the normalized moment. Uniform TV envelope exp(2x)-1.
x=ell*m
expLO=lambda v:1-v
expHI=lambda v:1/(1-v)
dist=2*x/(1-2*x)
# Compare explicit normalized E_{0,rho} to E_{m,rho}; the original D stays real
# positive on each chart. Density multiplier is nonzero by original norm.
err=h*(dg*m+g0*dist)
print('m',float(m), 'reference-cancelled Llog',float(ell),'native full inverse cap',float(gi),'score L',float(dg),'w drift cap',float(wdrift),'margin',float(-hi0),'error',float(err))
if hi0+err>=0: raise SystemExit('mass chart blocked')
out=(lo0-err,hi0+err)
print('finite signed normalized chart', list(map(float,out)))
Path('e07_kl_nonzero_mass_fiber.json').write_text(json.dumps(dict(scope=R['scope'],max_abs_mass=str(m),same_uncut_fiber_ratio=list(map(str,out)),original_m0_gate_sha=sha256(gate.read_bytes()).hexdigest(),mass_error=str(err),relative_log_density=str(ell)),indent=2))
