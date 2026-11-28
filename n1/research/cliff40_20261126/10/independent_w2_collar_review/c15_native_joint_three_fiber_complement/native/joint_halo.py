from fractions import Fraction as F
from math import factorial
from itertools import product,combinations
from pathlib import Path
from hashlib import sha256
P=lambda p:sha256(Path(p).read_bytes()).hexdigest()
assert P('strict-join.log')=='a447c81b5ede094b182d02b727065b78cfbb5860d0af9d8163186070f741b45c'
assert P('actual_join.npz')=='7ce685dbf2d1b0640fca29ebb45d99aadc7dd95eaaab309fd38ce59f652d4a2c'
for name,digest in {
 'parent-far.md':'862fdfdc8c3935e00695f569606ea017848f0a6e78894b242af36544afb809ad',
 'parent-complement.md':'6fd64a3a5fd344abfb722e7135d9c1b3e5f52ae862b00454bf3ac7ac9fdcd11b'
}.items():assert P(name)==digest
code=Path('fiber_gate.py').read_text()
exec(compile(code[:code.index('K1=')],'<actual one-far-link complement true geometry>', 'exec'))
g=((3,3,2,4),3)
n=0;j=0
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  v={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  if g not in v:continue
  n+=1
  assert not v.intersection(A) and not (v-{g}).intersection(nonflat)
  assert all(a!=0 or x[0]!=1 for x,a in v-{g})
  if e10 in v:
   assert x==(3,3,2,4) and (a,b)==(2,3);j+=1
assert n==6 and j==1
# normalized exact Wilson shear S° ∝ exp(40 f0+40 g0+8 f⋅g) within true shell.
# Each full joint marginal scalar stochastically dominates tilt46.4.
assert F(320,48)*(1-F(3,96))>F('6.4')
# Pure W normalized shell at fixed g >.95. Denominator 48 tilt after factoring maximum.
gm=code[code.index('def g(a,b):'):code.index("r=F('.08')")]
exec(compile(gm,'<one-axis exact normalizer>', 'exec'))
r=F('.08')
tail=(F(2)/F('3.14159'))*r**3/3*(1+F(1,2**63))/mass0
assert 8*(4+4*(1-r*r/2)-r)>63 and 1-tail>F('.95')
lam=F('46.4')
M=F(3)/lam/F('.95'); M4=F(15)/lam**2/F('.95')
# true same-law projected endpoints, resummed after all e1 values.
h=2/(1-2*F('.04')); dc=h*F('.00127')**2
k=F('.04517')+dc
bb=[F('.00558')+F('.15')*h*F('.00084'),F('.00634')+F('.15')*h*F('.00097')]
tt=[F('.00459')+F('.11')*h*F('.00084'),F('.00482')+F('.11')*h*F('.00097')]
ct=F('.01218')+dc
a=8*ct+16*k*k/(1-2*k);b=F('.0003')+8*dc
def expU(x):
 return sum(x**j/factorial(j) for j in range(48)) + x**48/factorial(48)/(1-x/49)
eps=F('.0002'); alpha=a+b*b/(4*eps)
C=(expU(2*alpha)-1)/2;R=expU(2*eps)
D=(1-2*eps-2*alpha*M,R*(1+C*2*M))
assert D[0]>0
# Genuine joint W and native Pf; Cauchy XiXj ≤ M4 for every pair.
R2=R*(M+2*C*M4)
R4=R*expU(2*alpha)*2*M4
B=rt(sum(v*v for v in bb));T=rt(sum(v*v for v in tt))
de=sum(2*x*y*rt(R2) for x,y in zip(bb,tt))+4*B*T*k*rt(R4)/(1-2*k)
from sys import argv
radius=F(argv[1]) if len(argv)>1 else F(0)
bw=400*radius
assert 0<=bw<F('.02')
D=D[0]*(1-bw),D[1]/(1-bw)
de=de/rt(1-bw,True)+F('5.60')*radius*rt(D[1])
uq=maxabs((1-D[0],D[1]-1))
exec(compile(code[code.index("A0={"):code.index('raw={}')],'<actual old e1 source raw>', 'exec'))
raw={}
for f,z in A0.items():
 e=F('1.415')*de if f=='P' else de
 raw[f]=(max(F(0),rt(D[0]*z[0],True)-e)**2,(rt(D[1]*z[1])+e)**2)
for f,v in A1.items():
 e=uq*rt(A0[f+'2'][1])+rt(D[1])*de
 raw[f]=(v[0]-e,v[1]+e)
mom={f:sc(v,(1/D[1],1/D[0]))for f,v in raw.items()}
V={}
for f in ('M','N'):
 V[f]=(max(F(0),mom[f+'2'][0]-maxabs(mom[f])**2),mom[f+'2'][1])
Z=((1+F('.0039'))/(1-F('.0039')))**2
lo=((1-F('.132')**2)*mom['P'][0]+V['M'][0])/Z-Z*V['N'][1]
hi=Z*(mom['P'][1]+V['M'][1])-V['N'][0]/Z
print('true common D/Dstar',*map(float,D),'joint true weighted source errors',float(de))
for f,v in raw.items():print('raw',f,*map(float,v))
print('original e1 full Kfar shell Kg full G4',float(lo),float(hi))
assert lo<hi
# Actual same W/Pf shell probability holds before fixing g and e1.
# Bound conditional single f resolvent after g,e1 even at all angles.
kf=F('.01218')+2*F('.046')**2/(1-2*F('.042'))
pf=((1+2*kf)/(1-2*kf))**4
assert F('.04517')**2+F('.00084')**2<F('.046')**2
assert F('.04')+F('.00097')<F('.042')
prob=1-Z*pf*tail/(1-2*bw)
print('original measured shell lower each fixed full g and e1',float(prob))
assert prob>F('.93')

if radius:
 R0=F('3e-6')
 assert radius>=R0
 # True original g regular conditional in this domain; full-field pointwise
 # W/Pf change under allowed exterior variation is paid before normalization.
 ggdiag=F('.012')+2*F('.046')**2/(1-2*F('.042'))
 ggpf=((1+2*ggdiag)/(1-2*ggdiag))**4
 pg=Z*ggpf/(1-2*bw)*(F(2)/F('3.14159'))*R0**3/3/mass0
 print('previous g cap conditional upper; native actual weighted gain',float(pg),float(1/pg))
 ni,ne=2176,1725
 n=ni+ne
 pl=F('.98')*F('.99')*(F('.2')*(radius/n)**3)**n/F(20**7776*3**124416)
 r1,r2=F('.001'),F('.04')
 ee=400*radius+400*ni*r1+66*ne*r2
 e=-(-ee.numerator//ee.denominator)
 pu=2*Z*3**e*(2**n*radius**(3*n)/factorial(3*n))/((F('.99')**2/3)**n*r1**(3*ni)*r2**(3*ne))
 def lower_exponent(x,cap):
  lo,hi=0,cap
  while hi-lo>1:
   k=(lo+hi)//2
   if x>F(1,10**k):hi=k
   else:lo=k
  return hi
 print('true whole complement mass bracket',lower_exponent(pl,300000),lower_exponent(pu,300000)-1)
 if radius==F('.00002'):
  assert F('-3.149e-6')<lo<hi<F('-3.1772e-7')
  assert pg<F('1e-14')/F('3.04')
  assert prob>F('.93746')
  assert pl>F(1,10**169225) and pu<F(1,10**65046)

import json,sys
if '--receipt' in sys.argv:
 Rbits=1<<160
 def dl(x):return F((x.numerator*Rbits)//x.denominator,Rbits)
 def du(x):return -dl(-x)
 def fmt(v):return [str(dl(v[0])),str(du(v[1]))]
 open_r=('radius' in globals()) and radius>0
 data=dict(scope='same native common-law e1 and g full SU2, far f across complement shell real Wilson coupled plaquette',
     radius=str(radius if open_r else 0),M_center='84/125',raw_units='common positive Dstar',
     raw={name:fmt(q) for name,q in dict(D=D,**raw).items()},
     measured_G4=fmt((lo,hi)),measured_shell_probability_lower=str(dl(prob)))
 if open_r:
  data.update(true_previous_to_expanded_weight_ratio_upper=str(du(pg)),complement_fraction_lower_power10=lower_exponent(pl,300000),complement_fraction_upper_power10=lower_exponent(pu,300000)-1)
 Path('raw-joined-halo.json' if open_r else 'raw-joined.json').write_text(json.dumps(data,indent=2)+'\n')
