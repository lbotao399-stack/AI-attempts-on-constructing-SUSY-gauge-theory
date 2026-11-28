from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
from mpmath import iv
iv.dps=45
source=Path('e07_kl_wide_x_directed_fourier.json')
ft=json.loads(source.read_text())['values']
read=lambda v:iv.make_mpf(tuple(map(tuple,v)))
G=[list(map(read,t))for t in ft]
L=(((0,1,0,0),2),((3,1,0,0),2),((5,0,0,0),0),((4,3,2,2),3),((0,0,0,1),0))
X=[s for y,k in L for s in (y,y[:k]+((y[k]+1)%6,)+y[k+1:])]
assert len(set(X))==10
def norm(a,b):
 i=0
 for x,y in zip(a,b):i=6*i+(y-x)%6
 return sum(abs(v) for v in G[i])
z=[sum(norm(a,b)for b in X)for a in X]
Z=F('.476')
print('true all-five-endpoint free AP row bounds',*[float(v.b)for v in z])
assert all(v.b<iv.mpf(Z.numerator)/Z.denominator for v in z)
# All links disjoint endpoints, ||D|| <=2 at every physical p/r/x/Q.
# The full inverse restricted to endpoint ports via block Neumann:
S=F('.31');
assert all(sum(norm(a,b)for b in X[6:]).b<iv.mpf('.31')for a in X[6:])
Gstrong=Z+Z**2*2/(1-2*S)
assert Gstrong*F('.004002')<1
Gports=Gstrong/(1-Gstrong*F('.004002'))
# pstar physical chord <.002; arbitrary p at <=.002, delta spin op <=2*sum chords.
shift=F('.008')
logp=4*Gports*shift/(1-Gports*shift)
assert logp<F('.055')
print('pstar physical true-D log drift upper',float(logp))
Path('e07_kl_wide_x_macro_q8_trueD.json').write_text(json.dumps(dict(max_row_upper=str(Z),G_ports=str(Gports),pstar_log_ratio_upper=str(logp),true_D_factor_upper=str(1/(1-logp)),fourier_sha=sha256(source.read_bytes()).hexdigest()))+'\n')
