from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import json
P0=Path('ifleft-right-restricted/check.py')
exec(P0.read_text().split("r=Q(1,25000)")[0])
pins={(5,3,4,3),(5,3,8,3)}
sr=[(f,p)for p in pins for f in Y if p in nb(f) and C[f]&inside]
assert len(sr)==4 and len({f for f,p in sr})==4
assert all(len(C[f]&inside)==1 and co(f,p)==(1,0)for f,p in sr)
mark=lambda f:sum(abs(co(f,v)[1]) for v in nb(f))
assert sorted(mark(f)for f,p in sr)==[0,0,0,1]
assert not any(set(e)&pins and set(e)&inside for e in pure)
fixedmark=[(f,p)for p in pins for f in Y if p in nb(f) and not(C[f]&inside) and mark(f)]
assert fixedmark==[((4,3,4,3),(5,3,4,3))]
assert mark(fixedmark[0][0])==3 and abs(co(*fixedmark[0])[1])==1
# Common anchors (p1, p2) chart interiors, all relative angle centers allowed.
# For every base chart point with its real coordinates at least radius from endpoints,
# a pair of independent closed SU2 chord caps remains in certified broad pointwise domain.
def newbound(r,t,tau):
 ex=Q(7,4)*r
 L0=ex/(1-2*ex)
 cb=Q(1154700539,10**9)*L0+L0*L0
 lp=tau/(1-2*tau)
 cp=Q(1154700539,10**9)*lp+lp*lp
 # Dynamic marked p1 intrinsic A,C,D sensitivities: 1/4, 7/4, 9/2+382/4.
 # Add independent fixed-source p1-unary sensitivities: 7/4, 31/4, 33/2.
 A=L0+Q(15,4)*t+lp+2*tau
 C=7*L0+Cr*t*t+7*lp+Q(19,2)*tau
 D=5*L0+382*cb+36*r+Q(9,2)*t+5*lp+382*cp+(Q(9,2)+Q(382,4)+24+Q(33,2))*tau
 err=(C+2*A*A)*E+2*A*D
 J=Z+penalty(r)+R0[1]+Jr*t*t
 return dict(cond_pointwise=up(J),cross=up(err),true_upper=up(err+J),passes=err+J<0)
r=Q(1,25000)
rows={str(t):{str(tau):newbound(r,t,tau)for tau in map(lambda n:Q(1,n),[12000,15000,18000,20000,25000,40000])} for t in map(lambda n:Q(1,n),[150,200,250])}
assert rows['1/150']['1/20000']['passes']
print(json.dumps(dict(cases=rows,dynamic_contacts=sorted(sr),fixedmark=fixedmark,source={str(p.relative_to(Path.cwd())if p.is_absolute() else p):sha256(p.read_bytes()).hexdigest()for p in [Path(__file__),P0,Path('ifleft-right-restricted/receipt.json')]}),indent=2))
