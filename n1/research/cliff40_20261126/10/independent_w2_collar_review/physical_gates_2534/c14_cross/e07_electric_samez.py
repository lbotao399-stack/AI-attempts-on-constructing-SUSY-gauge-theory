from fractions import Fraction as Q
from math import factorial
from collections import Counter
from pathlib import Path
import json
def ser(q,n,N=150):
 a=Q(1) if n is None else (q/2)**n/factorial(n); s=a
 for j in range(1,N+1):
  a*=q/j if n is None else q*q/(4*j*(n+j)); s+=a
 r=q/(N+1) if n is None else q*q/(4*(N+1)*(n+N+1))
 rn=q/(N+2) if n is None else q*q/(4*(N+2)*(n+N+2))
 return s,s+a*r/(1-rn)
jmin=Q('5.1942');jmax=Q('5.195')
ea,eb=ser(Q(3),None)
d=[]
for n in range(1,16):
 a,b=ser(Q(8),n+1); c,e=ser(Q(11),n+1)
 lo=n*(n+2)*(Q(11,8)*ea*a/e)**2
 hi=n*(n+2)*(Q(11,8)*eb*b/c)**2
 assert hi<jmax**2
 d.append((lo,hi))
assert d[4][0]>jmin**2
assert eb<21 and 21*17*Q(8,11)**16<jmax and Q(18,17)*Q(8,11)<1
rows=json.loads(Path('e07_whole_order.json').read_text())
electric=[x for x in rows if x['plane'][0]==0]
assert len(electric)==96
ct=Counter(('center' if x['outer']=='none' else 'outer',x['kind'])for x in electric)
assert ct=={('center','ELECTRIC_CAR_ON_GAP_ENDPOINT'):48,('outer','ELECTRIC_CAR_ON_GAP_ENDPOINT'):24,
('outer','ELECTRIC_CAR_SEPARATE_SLICE'):24}
h1=Q('1.201');h2=Q('1.733'); s=Q('2.646')
assert h1**12>9 and h2*h2>3 and s*s>7
c=3*8*s*jmax/32
uo=24*(h1+h2)*c; ui=48*h1*c
assert uo<726 and ui<595
assert Q('493.964')**2>244000 and Q('27.713')**2>768
assert Q(726+595)+Q('493.964')+Q('27.713')<1843
print('native beta11 comparison max true derivative constant between',float(jmin),float(jmax),'attains near n5; all degrees verified')
print('outer 48 fixed-site spin signed spectator factors',float(uo),'<726; central 48',float(ui),'<595; all source types combined <1843')
