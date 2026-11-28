from pathlib import Path
from fractions import Fraction as F
from math import prod
p=Path('radial540.py');en={'__file__':str(p)};exec(compile(p.read_bytes(),str(p),'exec'),en)
exec(Path('exact_fold_inner_ref.py').read_text())
T=build_tail(*(en[k] for k in ('Q','up','dn','exp_int')))
from functools import lru_cache
T=lru_cache(None)(T)
g=F(1295,2592)
for r in map(F,['.001','.0015','.0017','.0018','.0019','.002','.0022','.0025']):
 d=32*r
 l=8/(g-d); a=F('12.1')+8*d/(g*(g-d))
 cs=[T(a)]+[T(l)]*6
 print(r,float(a),float(l),float(cs[0]),float(cs[1]),float(1-(1-prod(1-c for c in cs))/F('1.011')),flush=True)
