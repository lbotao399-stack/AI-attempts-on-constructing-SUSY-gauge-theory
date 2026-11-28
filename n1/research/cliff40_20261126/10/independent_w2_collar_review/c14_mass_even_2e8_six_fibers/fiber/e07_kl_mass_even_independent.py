from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
q=F
p=Path('e07_full_kl_same_law_gate.json')
hsh=sha256(p.read_bytes()).hexdigest()
assert hsh=='f2c9693522ac6177008cde904387e54ab8fbacbeb49f88280c75163ff5298f25'
a,b=map(F,json.loads(p.read_text())['ratio'])
def cap(m):
 R=q('2.73')/(1-q('2.73')*m)
 sig=1-2*(q('.10322')+m*R*q('2.73'))
 U=R+2*R*R/sig
 eps=q('.04'); sd=1-eps*R
 l1=48*2*R**2/sig+4*eps*R**2/sd
 l2=48*(4*R**3/sig+(2*R**2/sig)**2)+4*(2*eps*R**3/sd+(eps*R**2/sd)**2)
 g1=2*q('26')*q('.001')*U**2
 g2=4*q('26')*q('.001')*U**3
 return sig,U,l1,l2,g1,g2
h=q('.0064407164864');g0=q('.00101')
m=q('5e-13');s,U,L,L2,g1,g2=cap(m)
ex=2*L*m
t=q(1)/(1-ex)-1
first=[h*g1*m,h*g0*t]
print('radius per term',*[float(x) for x in first],'shares',*[float(x/sum(first))for x in first])
x=q('2e-8');s,U,L,L2,g1,g2=cap(x)
assert s>q('.77')
G=g0+g1*x
# d^2/dm^2 E_m f = E f'' +2Cov(f',ell')+Cov(f,ell'')
# +E[(f-E f)(ell'-E ell')²].
# Cauchy with real bounded variables gives covariance <= norm products
# (Var X <= max|X|²), centered score term <=2||f||∞ Var ell'.
R2_components=[h*g2,2*h*g1*L,h*G*L2,2*h*G*L*L]
R2=sum(R2_components)
err=R2*x*x/2
assert b+err<0
# Sufficient unknown F'(0) upper absolute bound at target radius if no cancellation.
maxslope=(-b-err)/x
print('m-even R2 parts',*[float(v) for v in R2_components])
print('paired m average interval',float(a-err),float(b+err),'must prove |Rprime(0)| <',float(maxslope),'first-order naive',float(h*(g1+G*L)))
Path('e07_kl_mass_even_independent.json').write_text(json.dumps(dict(pair_scope='symmetric mean of two same-uncut-D conditional ratios, not each ratio',gate_sha=hsh,per_original_radius_mark_and_density=list(map(str,first)),even_radius=str(x),even_ratio_interval=list(map(str,(a-err,b+err))),second_derivative_parts=list(map(str,R2_components)),needed_odd_slope_absolute=str(maxslope)),indent=2))
