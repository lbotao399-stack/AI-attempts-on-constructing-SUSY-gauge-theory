from pathlib import Path
from fractions import Fraction as F
import hashlib,json,sys,numpy as np
from gram import grams,positive,edge_audit,PINS
from link_contract import common
from sympy import Rational
b=Path(sys.argv[1]).read_bytes(); assert hashlib.sha256(b).hexdigest()==PINS[810019]
u=np.frombuffer(b,dtype="<f8").reshape(1296,4,4)
g=F(2113,512); floor=g/(8*edge_audit((0,1,2,3))); assert floor==F(2113,98304)
ok,d=positive(grams(u,(0,1,2,3)),g); assert ok
M=common(1)[2]; raw=np.array(M,dtype=np.complex128)
for i in range(M.rows):
 for j in range(M.cols):
  x,y=M[i,j].as_real_imag();v=raw[i,j]
  assert x==Rational(float(v.real)) and y==Rational(float(v.imag))
print(json.dumps(dict(source_field=PINS[810019],W_floor=str(floor),minor_outward_lower=d,all_U_coefficients_exact_binary64=True),sort_keys=True))
