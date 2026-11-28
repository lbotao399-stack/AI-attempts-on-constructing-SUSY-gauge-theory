from pathlib import Path
from fractions import Fraction as F
from math import prod
p=Path('radial540.py');en={'__file__':str(p)};exec(compile(p.read_bytes(),str(p),'exec'),en)
exec(Path('exact_fold_inner_ref.py').read_text())
T=build_tail(*(en[k] for k in ('Q','up','dn','exp_int')))
for r,a in [('12.1','16.02'),('12.2','16.02'),('12.3','16.02')]:
 cs=[T(F(r))]+[T(F(a))]*6
 print(r,a,float(cs[0]),float(cs[1]),float(1-(1-prod(1-c for c in cs))/F('1.023')),flush=True)
