from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json,csv
D=Path('ifleft74-cycle5-score')
P=Path('ifleft74-cycle4')
s=(P/'budget.py').read_text()
exec(s[:s.index('# Whole radial')])
# At k=1, F'/F=E[1/(4(n+2))] under its positive power-series weights.
# Jensen, E n <= sqrt(Q)/2 <= 4, so F'/F>=1/24; F''/F'<=1/12.
# Each first h6 log slope >=59/144. Three factors dominate exp(6g/5).
assert 3*Q(59,144)>Q(6,5)
# Exact coefficient-score ranges (positive Bernstein mixture).
ranges={}
for mode in ('U','B'):
 ids=[j for j in W[0] if j[0]==mode]
 scores=[div(W[0][j][1],W[0][j][0]) for j in ids]
 ranges[mode]=min(z[0] for z in scores)-Q('1e-7'), max(z[1] for z in scores)+Q('1e-7')
assert Q('24.91555')<ranges['U'][0]<ranges['U'][1]<Q('27.34841')
assert Q('24.66296')<ranges['B'][0]<ranges['B'][1]<Q('28.65943')
# F7 score is 2 E[n], monotone in squared argument by nonnegative variance.
def sc(v):
 z=Q(1); a=Q(1); b=Q(0)
 for j in range(1,31):
  z*=Q(v,4*j*(j+1));a+=z;b+=2*j*z
 # Successive term ratio <=1/50 beyond n=30, even at Q=64.
 assert Q(v,4*31*32)<Q(1,50)
 assert Q(v,4*31*32)*Q(31,30)<Q(1,50)
 return b/(a+z/49),(b+60*z/49)/a
lo=sc(36)[0];hi=sc(64)[1]
span=4+3*(hi-lo)+sum(m*(b-a) for (a,b),m in zip(ranges.values(),[1,2]))
assert span<Q(21)
Wbin={int(i):Q(hi)+Q('1e-18') for i,lo,hi in csv.reader((D/'shift.csv').open())}
assert set(Wbin)==set(range(16)) and 1<=sum(Wbin.values())<Q('1.005')
ea=sum(Wbin[i]*max(r[1] for r in cases[i:]) for i in range(16))
ek0=sum(Wbin[i]*max(r[2] for r in cases[i:]) for i in range(16))
ek=ek0+span*ea
def improve(e,ek):
 L=e/(1-e);g=ek/(1-e);E=Q(390);A=Q(1);Ak=Q(5);U=Q(5);Uk=Q(257,8)
 C=Q(1154700539,10**9)*L+L*L
 return Uk*L+U*E*C+U*g+2*A*L*(Ak+A*E)+2*A*(Ak*L+A*E*C+A*g)
c=improve(ea,ek)
j=json.loads(Path('ifleft74-cycle5/product/verified.json').read_text())
k=json.loads(Path('ifleft74-cycle5/verified.json').read_text())
other,old,radial,fifth=map(Q,k['physical_transfer_costs_outward'])
print('new angular',ul(c),'old',ul(old),'span',ul(span),'ea',ul(ea),'ek',ul(ek),'G1',float(lo),float(hi))
print(j.keys())
print(j.get('finite_upper_outward'))
if j.get('finite_upper_outward'):
 print('wide physical upper',ul(Q(j['finite_upper_outward'])+other+c+radial+fifth))
print('SHA', {str(p):sha256(p.read_bytes()).hexdigest()for p in [D/'shift.cpp',D/'shift.csv',D/'check.py',P/'budget.py',P/'local.csv',Path('ifleft74-cycle5/product/verified.json')]})
