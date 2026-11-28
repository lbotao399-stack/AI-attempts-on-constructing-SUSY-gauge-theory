from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal
import hashlib,json
from ising_interval import Orbit
p=Path(__file__).parent
pins={'ising_interval.py':'bdbf1202503f79e93262e04607197531a315fb054a51f49e17cf34f38a7e119c',
      'native.json':'b79ddf2ae3c8856022dc57ca0b196e7d8cf0a658b23ad68c02694b8f72604fa2',
      'ports.json':'7b0597cce9486de10d9d9c698c61f7896db8e7b437d4eee7e21ab865fa346651'}
for f,h in pins.items():assert hashlib.sha256((p/f).read_bytes()).hexdigest()==h
N=36;V=N**4;cap=F(1,12*V)
pulses={1,12,13}
reflected={(-s)%N for s in pulses}
def idx(t):return int(t%N in pulses)
electric=[F(2,5)*(idx(t+1)-idx(t-1)) for t in range(N)]
# Each branch reference has two repeated physical leaves; sin(q^±1)=±4/5.
# In T3=-i sigma_3/2 conventions F01^3=(sum imaginary leaf coefficients)/2, so
# each ± temporal neighbor relative contributes ±4/5.
electric=[2*x for x in electric]
assert {j:x for j,x in enumerate(electric) if x}=={0:F(4,5),2:F(-4,5),11:F(4,5),12:F(4,5),13:F(-4,5),14:F(-4,5)}
def card(d):return sum(electric[s]*electric[(s+d)%N] for s in range(N))/N
def temporal_trace_mask(P,a):
 return tuple(int((t+a)%N in P)!=int((t+1+a)%N in P) for t in range(N))
masks={temporal_trace_mask(P,a) for P in (pulses,reflected) for a in range(N)}
assert len(masks)==72
E={d:card(d) for d in (11,12,13)}
assert E=={11:F(8,225),12:F(8,225),13:F(-4,225)}
assert all(card(t)==card(-t) for t in range(N))
def lg(x,n=150):
 r=F(x-1,x+1)
 s=2*sum(r**(2*i+1)/F(2*i+1) for i in range(n))
 return s,s+2*r**(2*n+1)/((2*n+1)*(1-r*r))
beta=tuple(8*(a+b) for a,b in zip(lg(2),lg(3)))
M=Orbit([0]*N,[23328]*N,beta);d=M.I;pt=d.point
C={j:M.moment((0,j)) for j in (11,12,13)}
def power(x,k):
 y=pt(1)
 for _ in range(k):y=d.mul(y,x)
 return y
def y(a,t):
 p,q=power(a,35-t),power(a,t-1)
 b=d.mul(pt(2),d.add(pt(1),power(a,36)))
 return (d.div(d.sub(p,q),b),d.div(d.add(p,q),b))
def rp(m):
 a=d.add(pt(1),d.interval(m));u,v,w=(y(a,t) for t in (11,12,13))
 c1=d.mul(pt(4),d.mul(d.add(d.mul(pt(4),C[12]),pt(E[12])),v[0]))
 c2=d.mul(pt(4),d.mul(d.sub(d.mul(pt(4),C[12]),pt(E[12])),v[1]))
 z1=d.mul(pt(-2),d.sub(d.mul(pt(E[13]),w[1]),d.mul(pt(E[11]),u[1])))
 z2=d.mul(pt(2),d.sub(d.mul(pt(E[13]),w[0]),d.mul(pt(E[11]),u[0])))
 s1=d.sub(d.mul(pt(8),d.sub(d.mul(C[13],w[1]),d.mul(C[11],u[1]))),z1)
 s2=d.sub(d.mul(pt(8),d.sub(d.mul(C[13],w[0]),d.mul(C[11],u[0]))),z2)
 return (c1,c2,z1,z2,s1,s2)
rho=F(json.loads((p/'ports.json').read_bytes())['source_port_only_upper'])+F(1,2**1000)
def calc(row):
 c1,c2,t1,t2,s1,s2=row
 return d.sub(d.mul(s2,t1),d.mul(s1,t2)),d.sub(d.mul(c1,t2),d.mul(c2,t1))
def drift(x,which):
 # Use interval arithmetic for absolute sums, no context-default Decimal sum rounding.
 vv=d.sum(pt(max(x[k].lo.copy_abs(),x[k].hi.copy_abs())) for k in which)
 e=pt(rho)
 return d.add(d.mul(vv,e),d.mul(pt(2),d.mul(e,e))).hi

def centered_from_shift(m):
 aa=d.add(pt(1),d.interval(m))
 def c(j):
  x,yv=y(aa,j)
  return (d.mul(pt(4),d.mul(d.add(d.mul(pt(4),C[j]),pt(E[j])),x)),
          d.mul(pt(4),d.mul(d.sub(d.mul(pt(4),C[j]),pt(E[j])),yv)))
 return tuple(d.mul(pt(F(1,2)),d.sub(a,b)) for a,b in zip(c(13),c(11)))
rows={}
for lab,m in [('lo',-cap),('hi',cap),('tube',(-cap,cap)),('zero',F(0))]:
 rr=rp(m);pi,dd=calc(rr)
 c1,c2,t1,t2,s1,s2=rr
 a=d.add(s2,d.mul(pt(2),t2));b=d.add(s1,d.mul(pt(2),t1))
 aa,bb=centered_from_shift(m)
 assert aa.lo<=a.hi and a.lo<=aa.hi and bb.lo<=b.hi and b.lo<=bb.hi
 sigma=d.add(d.mul(b,t1),d.mul(a,t2))
 W=d.sub(d.mul(c1,a),d.mul(c2,b))
 d2=d.add(d.mul(a,a),d.mul(b,b))
 rows[lab]=dict(pi=pi.wire(),sigma=sigma.wire(),delta=dd.wire(),W=W.wire(),M=d2.wire())
assert Decimal(rows['lo']['pi'][0])>0 and Decimal(rows['hi']['pi'][1])<0
assert Decimal(rows['tube']['delta'][1])<0 and Decimal(rows['tube']['W'][1])<0
c1,c2,t1,t2,s1,s2=rp(F(0))
d1,d2=centered_from_shift(F(0))
z=d.interval((F(-1,20),F(1,20)))
wide=[d.add(x,z) for x in (c1,c2,d1,d2)]
wWide=d.sub(d.mul(wide[0],wide[2]),d.mul(wide[1],wide[3]))
assert wWide.hi<0
rows['complement_obstruction_at_zero']=dict(c1=c1.wire(),c2=c2.wire(),d1=d1.wire(),d2=d2.wire(),
  W_box_if_each_hole_abs_le_1over20=wWide.wire())
print(json.dumps(dict(scope='restricted actual orbit only, NOT unconditioned',beta=M.beta.wire(),mCap=str(cap),rows=rows),indent=2))
