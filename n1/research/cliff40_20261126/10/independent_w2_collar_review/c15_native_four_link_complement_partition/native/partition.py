from pathlib import Path
from hashlib import sha256
for source,pin in {
'fourth_final.py':'5c8cecc292f7aa0d8442f3211efa1db330c4cbe903946c1add6f83a7d2fd7b82',
'c15_native_fourth_complement_wilson_star.md':'7a8e0597fafdbd45fdb755c52f0990cb87fe064cbb2db2e4aa738f69d90b6216',
'strict-fourth.log':'de1a7f5c2664b512581b8d184356c638be8eab372a9c02d4f3bca0f44aa7c6fe',
}.items():assert sha256(Path(source).read_bytes()).hexdigest()==pin,source
from hashlib import sha256
for f,a in {
 'strict-fourth.log':'de1a7f5c2664b512581b8d184356c638be8eab372a9c02d4f3bca0f44aa7c6fe',
 'actual_fourth_star.npz':'26048aa707b71b3c8e1a23d43d0e4864187885fbf0dffe3bac38222d322d1b30',
 'pinned-source-halo.md':'453d6a3849b10fdbded7384dbc1b9ad4dca34771805da4357a971128825262d7',
 'pinned-three.md':'890370b6111acaf1ae434e80315262cda206317104d8f332b0e1961ef6037155',
}.items():assert sha256(Path(f).read_bytes()).hexdigest()==a,f
src=Path('joint_gate.py').read_text()
exec(compile(src[:src.index('# normalized exact Wilson')],'<actual pair geometry and pinned ancestors>', 'exec'))
H=((3,3,4,4),3)
n=0; shared=set()
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  v={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  if H not in v:continue
  n+=1
  assert e1 not in v and not (v-{H}).intersection(nonflat)
  assert all(a!=0 or x[0]!=1 for x,a in v-{H})
  assert g not in v
  if e10 in v:shared.add((x,a,b))
assert n==6 and shared=={((3,3,3,4),2,3)}
# Actual Wilson star center f; leaves g,H. Only f has shell.
assert 2*F(320,48)*(1-F(3,96))>F('12.9')
gm=src[src.index("gm=code["):src.index('lam=F(')]
# use the exact original axial normalizer, but now real center field 4I+g+H.
gm=gm[:gm.index('tail=')]+"""tail=(F(2)/F('3.14159'))*r**3/3*(1+F(1,2**30))/mass0
assert 8*(2+2*(1-r*r/2)-2*r)>30 and 1-tail>F('.95')
"""
exec(compile(gm,'<correct physical true Wilson shell>', 'exec'))
lam=F('44.9');y=F(3,2)/lam;y2=F(15,4)/lam**2
L2=y/8+3*(F(1,48)+(F(1,32)-F(1,48))*y/2)
L4=y2/64+10*y/256+15*(F(1,2304)+(F(1,1024)-F(1,2304))*y/2)
M=[2*y/F('.95'),L2/F('.95'),L2/F('.95')]
M4=[4*y2/F('.95'),L4/F('.95'),L4/F('.95')]
import sys
part=sys.argv[2] if len(sys.argv)>2 else 'union'
assert part in ('union','f-shell','g-shell','h-shell','all','triple-cap')
# All three genuinely have all directions. f/g caps are BOTH geodesic poles.
# E2/E3 use actual conditional Wilson: given f, original pure W leaves separate.
# When f at either pole within .08, sin²(tilt orientation) <= .08²/16.
if part in ('g-shell','h-shell'):
 d=r*r/16
 L2=d+F(3,32)
 L4=d*d+10*d/32+F(15,32**2)
 M=[r*r,L2/F('.95'),L2];M4=[r**4,L4/F('.95'),L4]
 if part=='h-shell':
  M=[r*r,r*r,L2/F('.95')];M4=[r**4,r**4,L4/F('.95')]
if part=='all':
 M=[F('.95')*w for w in M];M4=[F('.95')*w for w in M4]
if part=='triple-cap':
 M=[r*r]*3;M4=[r**4]*3
h=2/(1-2*F('.04'));dc=h*F('.00155')**2
k=F('.0581')+dc
bb=[F('.00558')+F('.15')*h*F('.00084'),F('.00634')+F('.15')*h*F('.00097'),F('.00636')+F('.15')*h*F('.00097')]
tt=[F('.00459')+F('.11')*h*F('.00084'),F('.00482')+F('.11')*h*F('.00097'),F('.00483')+F('.11')*h*F('.00097')]
ct=F('.01218')+dc
a=8*ct+24*k*k/(1-2*k);b=F('.0003')+8*dc
exec(compile(src[src.index('def expU(x):'):src.index("eps=F('.0002')")],'<true directed exponential>', 'exec'))
eps=F('.0002');alpha=a+b*b/(4*eps)
C=(expU(3*alpha)-1)/3;R=expU(3*eps)
D=(1-3*eps-alpha*sum(M),R*(1+C*sum(M)))
R2=[R*(v+C*rt(w)*sum(map(rt,M4)))for v,w in zip(M,M4)]
R4=R*expU(3*alpha)*sum(M4)
B=rt(sum(v*v for v in bb));T=rt(sum(v*v for v in tt))
de=sum(2*x*y*rt(w) for x,y,w in zip(bb,tt,R2))+4*B*T*k*rt(R4)/(1-2*k)
import sys
radius=F(sys.argv[1]) if len(sys.argv)>1 else F(0)
assert 48+(8*2+24*2*F('.463'))/(2*F('.47'))<90
bw=90*radius
assert 0<=bw<F('.02')
D=D[0]*(1-bw),D[1]/(1-bw)
de=de/rt(1-bw,True)+F('5.60')*radius*rt(D[1])
exec(compile(src[src.index('uq=maxabs('):src.index("assert F('-2.8e-6')")],'<original raw receiver same body>', 'exec'))
# Native conditional of far f and new H before their source averaging.
assert F('.0581')**2+F('.00155')**2<F('.059')**2
assert max(F('.04'),F('.0581'))+F('.00155')<F('.060')
kone=F('.01218')+2*F('.059')**2/(1-2*F('.060'))
pf=((1+2*kone)/(1-2*kone))**4
p=1-Z*pf*tail/(1-2*bw)
print('actual f shell weighted survival each fixed old actives',float(p))
def vair(v,e):
 return max(F(0),rt(D[0]*v[0],True)-e)**2/D[1],(rt(D[1]*v[1])+e)**2/D[0]
vm=vair((F('9.26443e-7'),F('1.00077e-6')),de)
vn=vair((F('2.81989e-6')-F('.00001966')**2,F('2.94960e-6')),de)
hv=Z*(mom['P'][1]+vm[1])-vn[0]/Z
lv=((1-F('.132')**2)*mom['P'][0]+vm[0])/Z-Z*vn[1]
print('actual joint variance using shared D',float(lv),float(hv))



assert radius==F('.00002')
bcap=1-p
assert bcap<F('.06510')
# Exact same physical theta cap bound at each original active marginal given every other link.
# Leaf near -I is suppressed even more strongly; centre estimate is safe for all three.
three=bcap**3
assert three<F('.000276')
print('native disjoint partition',part,'measured 3-pole-cap remainder upper',float(three))
assert hv<0 and p>F('.93490')
bound={'union':'-2.5369e-8','f-shell':'-2.5369e-8','g-shell':'-7.7413e-8','h-shell':'-3.6673e-7','all':'-5.5240e-8','triple-cap':'-6.8007e-7'}
if part in bound:assert hv<F(bound[part])
# True positive probability of second piece, independently of first-shell deck:
assert 8*(1+3*r*r+2*r)<10
assert F(2)/F('3.14159')/16**3<F('.013')**2
pos_f=F('.2')*r**3*(1-2*bw)/(3**10*F('.013')*Z*pf)
assert pos_f*p>F('8e-8')
print('strict lower on g-shell/f-positive-cap actual piece',float(pos_f*p))

import json
if '--receipt' in sys.argv:
 Rbits=1<<160
 def dl(x):return F((x.numerator*Rbits)//x.denominator,Rbits)
 def du(x):return -dl(-x)
 def fmt(v):return [str(dl(v[0])),str(du(v[1]))]
 scope={
 'all':'e1,f,g,h full SU2', 'union':'e1 full SU2; at least one f,g,h in shell',
 'f-shell':'e1,g,h full SU2; f shell', 'g-shell':'e1,h full SU2; f both polar caps; g shell',
 'h-shell':'e1 full SU2; f,g both polar caps; h shell', 'triple-cap':'e1 full SU2; f,g,h all in both-pole cap sets'}
 rawrec=dict(release=scope[part],
  radius=str(radius),raw_units='same positive Dstar: native one-link e1 anchor times exact pure-W normalization on THIS part',M_center='84/125',raw={name:fmt(q) for name,q in dict(D=D,**raw).items()},
  true_joint_correlated_z0_variance={name:fmt(q) for name,q in dict(M=vm,N=vn).items()},
  measured_G4_from_raw_rectangle=fmt((lo,hi)),measured_G4_with_joint_variance=fmt((lv,hv)),measured_shell_probability_lower=str(dl(p)))
 rawrec.update(radial_partition=part,measured_triple_cap_probability_upper=str(du(three)),positive_f_cap_g_shell_probability_lower=str(dl(pos_f*p)))
 Path('partition-'+part+'.json').write_text(json.dumps(rawrec,indent=2)+'\n')
