# Candidate generation only: replace ambiguous Apple BLAS floating-status matmul with NumPy direct contraction.
# Preserve exact original operator, residual, dyadic format, Gram and interval checks.
from pathlib import Path
import hashlib
import numpy as np
import platform,warnings
d=Path(__file__).resolve().parent
p=d/'verify_c15_seven_weighted.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='460e695e5f1c5ac8da45c60f5bc7b54c523015f6874891e6308091ebf91bbd60'
src=p.read_text()
line=' exec(compile(p.read_text(),p.name,\'exec\'),en)'
block=''' source=p.read_text()
 if file in ('verify_c15_star_projected_green.py','verify_c15_star_projected_green0.py'):
  old="X=Y-(R.reshape(N*4,C*4)@np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1))).reshape(Y.shape)"
  assert source.count(old)==1
  source=source.replace(old,"""rhs=qapply(qf,Y).reshape(C*4,-1)
assert all(np.isfinite(a).all() for a in (R,Y,S,rhs))
Z=np.linalg.solve(S,rhs)
assert np.isfinite(Z).all()
raw=np.einsum("ik,kj->ij",R.reshape(N*4,C*4),Z,optimize=False)
assert np.isfinite(raw).all()
X=Y-raw.reshape(Y.shape)
assert np.isfinite(X).all()
""")
 exec(compile(source,p.name,'exec'),en)'''
assert src.count(line)==1
print('strict interpreter',platform.python_version(),'NumPy',np.__version__,platform.platform(),flush=True)
warnings.simplefilter("error")
with np.errstate(all='raise'):
 exec(compile(src.replace(line,block),p.name,'exec'),{'__file__':str(p)})
