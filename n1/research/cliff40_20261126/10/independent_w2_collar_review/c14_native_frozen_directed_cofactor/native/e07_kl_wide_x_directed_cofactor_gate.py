from pathlib import Path
from hashlib import sha256
from mpmath import iv
import json
iv.dps=37
read=lambda x:iv.make_mpf(tuple(tuple(v)for v in x))
base=Path('e07_kl_wide_x_directed_cofactor.json')
d=json.loads(base.read_text())
assert len(d['nodes'])==72
v=[list(map(read,row)) for row in d['nodes']]
assert all(a.b<0<b.a and a.delta.b<iv.mpf('3e-43') and b.delta.b<iv.mpf('3e-43')for _,a,b in v)
raw=sum(w*(a+b)/2 for w,a,b in v)
again=read(d['even'])
assert raw._mpi_==again._mpi_
assert again.delta.b<iv.mpf('1e-41') and again.b<0
print('strict frozen even native full-x sign:',again,'width:',again.delta.b)
print('cofactor receipt SHA256',sha256(base.read_bytes()).hexdigest())
