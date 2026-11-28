from pathlib import Path
from mpmath import iv
from hashlib import sha256
import json
iv.dps=50
p=Path('e07_kl_wide_x_complete_r_radial_rule.json')
D=json.loads(p.read_text())
v=lambda z:iv.make_mpf(tuple(tuple(a)for a in z))
A=v(D['p_a']);AX=v(D['p_ax'])
X=AX/A
C=iv.sqrt(X);B=iv.sqrt(1-X)
s=B/(1+C)
n=B**2*C
gain=A/n
assert C.a>0 and B.a>0 and gain.a>0
assert s.a>iv.mpf('.00084') and s.b<iv.mpf('.00085')
out=dict(scope='one exact Gaussian p node for frozen complete-r angular orbit or conjugation-closed line',p_cos=C._mpi_,p_sin=B._mpi_,p_cayley=s._mpi_,multiplier=gain._mpi_,
 source_sha256=sha256(p.read_bytes()).hexdigest(),restriction='affine Q after genuine color3-closed r inversion orbit only')
Path('e07_kl_wide_x_p_gaussian_one_node.json').write_text(json.dumps(out)+'\n')
print('effective actual p Cayley',s,'exact p multiplier',gain)
