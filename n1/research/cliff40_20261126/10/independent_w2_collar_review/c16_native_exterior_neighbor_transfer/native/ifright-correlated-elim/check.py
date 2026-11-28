from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
import csv,json
pp=Path('ifleft-right-p12caps/check.py')
s=pp.read_text();exec(s[:s.rfind('r=Q(1,25000)')])
from fractions import Fraction as Q
from math import factorial as fac
DIR=Path('ifright-correlated-elim')
q=(5,5,2,3);x=(5,4,3,3);z=(5,6,3,3)
c1=(5,4,2,3);c2=(5,6,2,3)
assert q in R-QR and {x,z}<=QR
EV=set(nb(q))&Yr
assert len(EV)==7 and all(co(e,q)==(1,0)for e in EV)
bg={}
for e in EV:
 rem=set(nb(e))-(L|R|P)
 assert len(nb(e))==8
 assert set(nb(e))&(L|R|P)==({q,x}if e==c1 else {q,z}if e==c2 else {q})
 assert all(co(e,u)==(1,0) for u in set(nb(e))&(L|R|P)) 
 bg[e]=mm([co(e,u)for u in rem])
 assert bg[e][1:]==[0,0]
assert sorted(v[0]for v in bg.values())==[3,6,6,7,7,7,7]
prim=set(nb(q))-EV
assert len(prim)==1 and all(e not in L|R|P|Y|Yr and co(q,e)==(1,0)for e in prim)
assert all(any(co(w,e)[1] for e in nb(w))for w in [x,z])
# Pin bridge from left unrestricted actual core to right unrestricted outside, independent of collars.
bridge=[(6,3,8,4),(5,3,8,4),(5,3,8,3),(5,3,9,3),(5,4,9,3)]
assert bridge[0] in NEW-P and bridge[1] in Y and bridge[2] in P and bridge[3] in Yr and bridge[4] in R-QR
assert all(v in nb(u) and co(u,v)==(1,0)for u,v in zip(bridge,bridge[1:]))
assert not (set(bridge)&({q0 for _,q0,_ in effective}|QR))
p2=bridge[2]
bo=set(nb(p2))&(Y|Yr);bt={e for e in bo if e not in [bridge[1],bridge[3]]}
assert len(bo)==5 and len(bt)==3
assert all(co(p2,e)==(1,0)for e in nb(p2))
assert sorted(mm([co(e,v)for v in nb(e)if v!=p2])[0]for e in bt)==[3,7,7]
assert all(mm([co(e,v)for v in nb(e)if v not in [p2,other]])==[6,0,0] for e,other in [(bridge[1],bridge[0]),(bridge[3],bridge[-1])])
A,B=Q(999999,1000001),Q(2000,1000001)
assert A*A+B*B==1 and 2*(1-A)<Q(1,250)**2
# Uniform signed thermal tail for seven F factors and exp of degree48.
fe=Q(16**25,fac(25)*fac(26))/(1-Q(16,26*27))
fk=50*Q(16**25,fac(25)*fac(26))/(1-Q(16,25*27))
xe=Q(1,fac(49))/(1-Q(1,50))
xk=Q(49,fac(49))/(1-Q(1,49))
e0=7*fe+3*xe;e1=7*fk+3*xk+120*e0
assert e0<Q('2e-21') and e1<Q('1e-18')
def pad(z,e):return a(z,(-e,e))
def row(r):return list(zip(*[iter(map(Q,r))]*2))
def rat(t):return [str(-Q(up(-t[0]))),up(t[1])]
tape=[row(r) for r in csv.reader((DIR/'raw.csv').open())]
assert len(tape)==10
rows=[]
for a0,b0 in zip(tape[:5],tape[5:]):
 c=[(max(a[0],b[0]),min(a[1],b[1])) for a,b in zip(a0,b0)]
 assert all(x[0]<=x[1] for x in c)
 pp=c[0][1]/(1-e0);rows.append([pad(c[0],e0*pp),pad(c[1],e1*pp),pad(c[2],e1*pp)])
pp,pm,mp,mm0,po=rows
same=pp;opp=pm
for i in range(3):
 assert pp[i]==mm0[i] and pm[i]==mp[i]
 assert opp[i][1] < po[i][0] < po[i][1] < same[i][0]
odds=d(m(pp[0],mm0[0]),m(pm[0],mp[0]))
bshift=scalar(sub(d(same[1],same[0]),d(opp[1],opp[0])),2)
assert odds[0]>1 and bshift[0]>0
out=dict(scope='literal unrestricted right one-odd and seven adjacent even elimination, two surviving genuine marked-cap odds kept jointly',backgrounds={str(e):b for e,b in bg.items()},raw_T_K_and_x_link_K=list(map(lambda r:list(map(rat,r)),rows)),strict_same_over_opposite_weight=rat(d(same[0],opp[0])),positive_cross_ratio=rat(odds),thermal_log_cross_ratio_derivative=rat(bshift),physical_p2_bridge=bridge,p2_bridge_context_W="exp(3 k u) F3 F7^2 on true p2 radial band with other p2-neighbor spins anchored; strict Gram determinant by the same positive square",remaining_exterior_integrated=False,reason='T depends on still-source-active x,z; old integrated x supplier must remove old q link and retain x for the convolution',sha={str(f.relative_to(Path.cwd())if f.is_absolute()else f):sha256(f.read_bytes()).hexdigest()for f in [Path(__file__),DIR/'solve.cpp',DIR/'raw.csv',Path('native48_orbit_shell_sixth_4ax_input_145.txt'),Path('native48_orbit_shell_sixth_4ax_input_151.txt'),Path('native48_orbit_shell_sixth_halves.json')]})
print(json.dumps(out,indent=2))
