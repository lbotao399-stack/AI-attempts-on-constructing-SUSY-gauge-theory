from fractions import Fraction as F
from pathlib import Path
import hashlib,json
p=Path(__file__).parent
pins={'out.json':'c051192156825f9bb43dc21fead496c62a2cb8499a88de4715ef397d4d76741b','ports.json':'7b0597cce9486de10d9d9c698c61f7896db8e7b437d4eee7e21ab865fa346651'}
for s,h in pins.items():assert hashlib.sha256((p/s).read_bytes()).hexdigest()==h
vals=json.loads((p/'out.json').read_bytes())['rows']['complement_obstruction_at_zero']
ports=json.loads((p/'ports.json').read_bytes())
rho=F(ports['source_port_only_upper'])+F(1,2**1000)
err=F(529,10000)
def wd(z,r): a,b=map(F,z);return a-r,b+r
def pm(x,y):
 a,b=min(a*b for a in x for b in y),max(a*b for a in x for b in y);return a,b
c1,c2,d1,d2=(wd(vals[k],err+n*rho) for k,n in [('c1',1),('c2',1),('d1',3),('d2',3)])
wup=pm(c1,d1)[1]-pm(c2,d2)[0]
assert wup<F(-6,10000)
N=36;V=N**4;M=3*V+1
assert F(11,4)**2<8 and 700<2**10
exp=137*M+330*V
print(dict(cell_to_proxy_component_port_error=str(rho),complement_per_coordinate_tol=err.__str__(),
 W_strict_upper=float(wup),full_Haar_comp_amplitude_strict_lower_exp=exp+5,
 signed_complement='at least one of c1,c2,d1,d2, unnormalized original / positive Z_A',
 physical_witness=False))
