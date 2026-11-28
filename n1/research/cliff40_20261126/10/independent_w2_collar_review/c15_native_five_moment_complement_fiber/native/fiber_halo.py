from fractions import Fraction as F
from itertools import product,combinations
from math import factorial,isqrt
from pathlib import Path
from hashlib import sha256
P=lambda f:sha256(Path(f).read_bytes()).hexdigest()
for name,h in {
 'strict-far.log':'80cf9bca1ef03ebc8ddbe73c44990edee12d9d9c5c7c9aa3845bb559bc6b8943',
 'anchor-five.log':'40be3ad8cbffcd2620118d98519552f239bda0f8b9cc8ada4d6bbef6bfed1e13',
 'physical_compressed.npz':'261e8c338d2ea02377e026df80afe5a5ad68d0b3e977f4bdfe53ef458129477d',
 'actual_tenth.npz':'1b682f2edb57d309f0ae7bfd1f5d1dcf773f307ceaf46d9305ebd082b297f6c4',
}.items():assert P(name)==h,name
e10=((3,3,3,4),3);e1=((0,1,0,0),1)
A=[e1,((3,4,3,3),1),((3,4,2,3),1),((3,4,4,3),1),((3,3,4,5),2),((3,3,1,1),2),((0,3,1,3),2),((5,3,1,3),2),((0,3,1,4),2)]
assert e10 not in A and e10[0][e10[1]]%3==1
sh=lambda x,a: tuple((t+(i==a))%6 for i,t in enumerate(x))
nonflat={((0,1,0,0),2),((1,0,0,0),0),((0,1,1,0),1)}
n=0
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  v={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  if e10 not in v:continue
  n+=1
  assert not v.intersection(A) and not (v-{e10}).intersection(nonflat)
  assert all(a!=0 or x[0]!=1 for x,a in v-{e10})
assert n==6
def rt(x,lower=False):
 assert x>=0
 N=10**15; y=x*N*N; z=isqrt(y.numerator//y.denominator)
 return F(z if lower else z+1,N)
def sc(a,b):
 q=[x*y for x,y in product(a,b)]
 return min(q),max(q)
def maxabs(a):return max(map(abs,a))
K1=F('.04');d=F('.00084');h=2/(1-2*K1)
k=F('.01218')+h*d*d
b=F('.00558')+F('.15')*h*d
t=F('.00459')+F('.11')*h*d
r0=F('3e-6'); e0=400*r0
D=((1-2*k)**4*(1-e0),(1+2*k)**4/(1-e0))
de=2*b*t/(1-2*k)+F('5.60')*r0
assert de<F('.000075')
w=maxabs((1-D[0],D[1]-1))
# Actual common raw reference Dstar = anchored physical e1 normalization
# times genuine W-only e10 shell probability-Haar factor, no unknown separate denominators.
A0={'P':(F('1.17606e-7'),F('1.59361e-7')),
    'M2':(F('9.26443e-7'),F('1.003e-6')),
    'N2':(F('2.81989e-6'),F('2.94960e-6'))}
A1={'M':(F('-.000036'),F('.000007')),
    'N':(F('-.00001966'),F('.00001966'))}
raw={}
for s,z in A0.items():
 e=F('1.415')*de if s=='P' else de
 raw[s]=(D[0]*max(F(0),rt(z[0],True)-e)**2,D[1]*(rt(z[1])+e)**2)
for s,m in A1.items():
 e=de+w*(rt(A0[s+'2'][1])+de)
 raw[s]=(m[0]-e,m[1]+e)
mom={s:sc(z,(1/D[1],1/D[0])) for s,z in raw.items()}
V={}
for key in ('M','N'):
 V[key]=(max(F(0),mom[key+'2'][0]-maxabs(mom[key])**2),mom[key+'2'][1])
Z=((1+F('.0039'))/(1-F('.0039')))**2
low=((1-F('.132')**2)*mom['P'][0]+V['M'][0])/Z-Z*V['N'][1]
high=Z*(mom['P'][1]+V['M'][1])-V['N'][0]/Z
print('common same-body directed raw D/Dstar',*map(float,D),'source translation',float(de))
for k0,v in raw.items():print('raw',k0,*map(float,v))
print('actual z=log2 G4 using raw C receiver',float(low),float(high))
assert F('-3.349e-6')<low<high<F('-2.4265e-7')
# Physical shell θ∈[.08,π-.08], full axes. Native pure Wilson full normalizer lower.
def g(a,b):
 def e(n):return (-24)**n*(b**(3+2*n)-a**(3+2*n))/(factorial(n)*(3+2*n))
 return F(7,11)*(1-b*b/6)**2*sum(e(j) for j in range(80))
mass0=sum(g(F(j,100),F(j+1,100)) for j in range(70))
assert mass0>F('.0023')
r=F('.08')
p=(F(2)/F('3.14159'))*r**3/3*(1+F(1,2**95))/mass0
assert 48*(2-r*r/2)>95
q=1-Z*D[1]/D[0]*p
print('same measured shell conditional mass even at every fixed native e1 >',float(q))
assert q>F('.94')

import json,sys
if '--receipt' in sys.argv:
 def ser(v):return list(map(str,v))
 file='raw-fiber-halo.json' if 'r0' in globals() else 'raw-fiber.json'
 payload=dict(shell_endpoints=['.08','pi-.08'],kind='true same-law native complement conditional',
     exterior_total_geodesic_radius=str(globals().get('r0',F(0))),raw_units='same positive physical Dstar',M_center='84/125',
     raw_components={k:ser(v)for k,v in {'D':D,**raw}.items()},
     measured_conditional_G4=ser((low,high)),measured_far_shell_probability_lower=str(q))
 Path(file).write_text(json.dumps(payload,indent=2)+'\n')

n_ext=3904-2
v=F('.98')*F('.99')*(F('.2')*(r0/n_ext)**3)**n_ext/F(20**7776*3**124416)
loE,hiE=0,300000
while hiE-loE>1:
 dE=(loE+hiE)//2
 if v>F(1,10**dE):hiE=dE
 else:loE=dE
print('actual measured positive complement halo mass >1e-%d'%hiE)
