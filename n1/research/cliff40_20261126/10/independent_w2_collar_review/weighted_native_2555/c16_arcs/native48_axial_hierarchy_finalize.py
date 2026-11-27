from fractions import Fraction as Q
from decimal import Decimal
from math import factorial
from pathlib import Path
import json
D=Path(__file__).parent
def read(name):return json.loads((D/name).read_text(),parse_float=Decimal)
n=23;t=Q(16**n,factorial(n)*factorial(n+1))
def tail(p,c=1):
 return c*n**p*t/(1-Q(16*(n+1)**p,(n+1)*(n+2)*n**p))
e0=tail(0)
s=tail(1)+2*e0;ss=tail(2)+6*e0;k=tail(1,2)+8*e0
sk=tail(2,2)+18*e0;ssk=tail(3,2)+58*e0
ls=s; lss=ss+(4+s)*s
lsk=sk+s*(8+k)+2*k
lssk=ssk+ss*(8+k)+6*k+2*(s*(18+sk)+2*sk)+2*((4+s)*s*(8+k)+4*k)
def error(f):
 W=8*f; T=42; K=78+42*W
 ds,dss,dsk,dssk=[5*x for x in (ls,lss,lsk,lssk)]
 R=f*k;dt=dss+(12+ds)*ds
 dtk=dssk+2*((6+ds)*dsk+54*ds)
 tv=((1+e0)**f-1)/4
 return dtk+2*tv*K+dt*(W+R)+T*R+6*tv*T*W
def interval(d,e):
 return Q(d[0])-e,Q(d[1])+e
def fmt(v):
 D0=10**15
 return [str(Q(D0*v[0]//1,D0)),str(Q(-(-D0*v[1]//1),D0))]
y={}
for key in ['15_-7_63','15_-8_63']:
 t=read(f'native48_axial_hier_{key}_topology.json')
 d=read(f'native48_axial_hier_{key}_raw.json')
 assert t['native_odd_factors']==92 and len(t['mark_roster'])==6 and len(t['sites'])==15
 y[key]=interval(d['mixed'],error(92))
v8=interval(read('native48_axial_multi_63.json')['mixed'],error(50))
diff={(k):fmt((v[0]-v8[1],v[1]-v8[0])) for k,v in y.items()}
assert all(x[1]<Q(-2558,1000) for x in y.values())
assert all(Q('-2.526e-8')<Q(x[0])<=Q(x[1])<Q('-1.702e-8') for x in diff.values())
out=dict(expanded_native_frozen_flow={k:fmt(v) for k,v in y.items()},old_8_flow=fmt(v8),five_active_star_tail_92=float(error(92)),
          five_active_star_tail_50=float(error(50)),difference_15_minus_8=diff,rank=89,edges_pair_kernel_nodes=14*89**2*23,
          no_periodic_or_global_sign=True)
print(json.dumps(out,indent=2))
