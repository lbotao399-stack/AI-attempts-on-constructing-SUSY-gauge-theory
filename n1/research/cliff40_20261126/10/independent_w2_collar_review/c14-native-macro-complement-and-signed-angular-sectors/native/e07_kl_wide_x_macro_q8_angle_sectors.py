from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from mpmath import iv
import json
iv.dps=60
read=lambda z:iv.make_mpf(tuple(tuple(x)for x in z))
P=lambda n:json.loads(Path(n).read_text())
rad=list(map(read,P('e07_kl_wide_x_complete_r_radial_rule.json')['weights']))
pf=read(P('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
t=read(P('e07_kl_wide_x_macro_quiet_receiver.json')['wilson_cap_over_full'])
le=F(P('e07_kl_wide_x_macro_q8_trueD.json')['pstar_log_ratio_upper']);l=iv.mpf(le.numerator)/le.denominator
pins={}
def re(i):
 pa=Path(f'e07_kl_wide_x_macro_q8_pr_equator{i}.json')
 pins[pa.name]=sha256(pa.read_bytes()).hexdigest()
 d=json.loads(pa.read_text())
 assert d['xradial']==1 and d['xaz']==i
 r=d['receipts']
 assert {(s['r'],s['sign'])for s in r}=={(x,y)for x in range(3)for y in [-1,1]} and len(r)==6
 return tuple(sum(rad[s['r']]/2*(read(s[k])-t*read(s['cap'+k]))for s in r)for k in ('N','D'))
pairs=[(0,3),(6,8),(1,4),(7,9),(2,5)] # 0, pi/6, pi/3, pi/2, 2pi/3
R=[]
for i,j in pairs:
 u,v=re(i),re(j)
 R.append((pf*(u[0]+v[0])/2,(u[1]+v[1])/2))
s=iv.sqrt(3)/2
# [1,cos2phi,sin2phi,cos4phi,sin4phi]; exact elimination.
A=iv.matrix([[1,1,0,1,0],[1,iv.mpf('.5'),s,iv.mpf('-.5'),s],[1,iv.mpf('-.5'),s,iv.mpf('-.5'),-s],[1,-1,0,1,0],[1,iv.mpf('-.5'),-s,iv.mpf('-.5'),s]])
J=[iv.lu_solve(A,iv.matrix([v[j]for v in R]))for j in range(2)]
J1,J2=J
# Independent closed-form coefficient extraction: no assumed reflection
# or vanishing signed Fourier modes; check the five-node interval solve.
for k,v in enumerate(J):
 f0,f30,f60,f90,f120=(u[k] for u in R)
 B=(f0-f90)/2
 AD=(f0+f90)/2
 E2=(f60+f120)/2+B/2
 A0=(2*E2+AD)/3
 D0=AD-A0
 U=(f60-f120)/(2*s)
 V=(f30-A0-B/2+D0/2)/s
 other=[A0,B,(U+V)/2,D0,(V-U)/2]
 assert all(a.a<=b.b and b.a<=a.b for a,b in zip(v,other))
DD=J2[0]+iv.mpf([-1,1])*sum(abs(v).b for v in J2[1:])
Dl=(DD*(1-l)).a;Du=(DD/(1-l)).b
assert Dl>0
# Exact angular sample-interval enclosure on specified continued sector.
# Wide angular arcs, not a local continuity assertion. Try largest integer
# multiples of pi/180 with bounded completed cells, then independent statement.
def rng(a,b,fun):return fun(iv.mpf([(iv.pi*a/180).a,(iv.pi*b/180).b]))
def cell(a,b):
 T=[1,rng(2*a,2*b,iv.cos),rng(2*a,2*b,iv.sin),rng(4*a,4*b,iv.cos),rng(4*a,4*b,iv.sin)]
 return sum(v*w for v,w in zip(J1,T))
negative={i:cell(i,i+1) for i in range(-45,45)}
positive={i:cell(i,i+1) for i in range(0,180)}
def arc(table,start,sign):
 f=(lambda i:table[i].b<0) if sign=='negative' else (lambda i:table[i].a>0)
 if not f(start):return None
 a=b=start
 while a-1 in table and f(a-1):a-=1
 while b+1 in table and f(b+1):b+=1
 return a,b+1,(max(table[i].b for i in range(a,b+1)) if sign=='negative' else min(table[i].a for i in range(a,b+1)))
neg=arc(negative,0,'negative');pos=arc(positive,60,'positive')
assert neg and pos
out=[]
for arc0,sign in [(neg,'negative'),(pos,'positive')]:
 a,b,raw=arc0
 mass=(iv.mpf(b-a)/180*Dl/Du).a
 print(sign,'azimuth degrees',a,b,'true raw ordered bound',raw,'repaired ordered bound',4900*raw/Du,'conditional repeated arc mass lower',mass)
 out.append(dict(deg=[a,b],sign=sign,raw=raw._mpi_,repair=(4900*raw/Du)._mpi_,equatorial_original_D_fraction_lower=mass._mpi_))
print('full real angular N coefficients',list(J1),'actual integrated D bound',Dl,Du)
Path('e07_kl_wide_x_macro_q8_angle_sectors.json').write_text(json.dumps(dict(scope='actual continuous x equator at middle radial m0, antipodal p/r full radial, Q outside .001, fixed w/no ambient',fourier_coeff=[z._mpi_ for z in J1],sectors=out,D_bounds=[Dl._mpi_,Du._mpi_],pins=pins),indent=2)+'\n')
