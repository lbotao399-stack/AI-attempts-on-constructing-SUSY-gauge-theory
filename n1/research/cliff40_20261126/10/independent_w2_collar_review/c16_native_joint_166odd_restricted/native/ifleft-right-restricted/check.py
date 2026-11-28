from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import contextlib,io,json
C0=Path('ifleft74-cycle5-collar/check.py')
with contextlib.redirect_stdout(io.StringIO()):
 exec(C0.read_text().split('rows={}')[0])
from fractions import Fraction as Q
from math import factorial as fac
Fpath=Path('if90-fullglue/check.py');src=Fpath.read_text()
exec(src[src.index('def a(X,Y)'):src.index('loc={}')])
PR={p for p in P if p not in {(5,3,4,3),(5,3,8,3)}}
assert len(PR)==2
inside=NEW-P
assert all(not (set(nb(f))&PR and C[f]&inside) for f in Y)
assert not any(set(e)&PR and set(e)&inside for e in pure)
assert not any(co(f,p)[1] for f in Y for p in set(nb(f))&PR)
assert len(mr)==10 and all(not (set(e)&P) and co(*e)[0]==1 for e in mr)
MYR={y for y in Yr if any(co(y,x)[1] for x in nb(y))}
RP0=[e for e in mr if not (set(e)&Yr)]
QR={q for q in R if any(q in e for e in RP0) or any(q in nb(y) for y in MYR)}
assert len(R)==90 and len(QR)==3 and len(Yr)==326 and len(MYR)==len(RP0)==3
assert all(not (set(nb(y))&P) for y in MYR)
modes={}
for y in sorted(MYR):
 hits=set(nb(y))&R
 assert len(hits)==1 and hits<=QR and all(co(y,x)==(1,0)for x in hits)
 assert len(nb(y))==8 and all(co(y,x)[0]==1 for x in nb(y))
 modes[y]=mm([co(y,x)for x in nb(y)])
assert sorted(m[2]for m in modes.values())==[1,3,3]
assert all(m[0]==8 and abs(m[1])==1 for m in modes.values())
assert all(not (set(e)&(R-QR)) and len(set(e)&R)==1 for e in RP0)
gss=sum(2*(dj*dj-8*dd) for h,dj,dd in modes.values())
assert gss==-106
F0,F1,F2=(Fder(64,h)for h in range(3));ph1=d(F1,F0);ph2=sub(d(F2,F0),m(ph1,ph1))
R0=a((-3,-3),scalar(a(ph1,scalar(ph2,64)),2*gss))
assert R0[1]<-3
v2=Q(7,864);v3=(Q(2,6**3)+Q(3,6**4)+Q(3,6**5))/8
Cr=Q(3,2)+3*(4*v2+Q(3,8)+46*7*v2)
Jr=Q(3,2)+3*(4*(4*v2+128*v3)+Q(3,4)+2*46*7*(2*v2+64*v3))
E=4*(len(Y)+len(Yr)) + len(pure)+len(Er)-8*len(Yr)
assert (len(Y),len(pure),len(Er)-8*len(Yr),E)==(266,250,278,2896)
def bound(r,t):
 ex=Q(7,4)*r
 L0=ex/(1-2*ex)
 cb=Q(1154700539,10**9)*L0+L0*L0
 ddA=L0+Q(15,4)*t
 ddC=7*L0+Cr*t*t
 ddD=5*L0+382*cb+36*r+Q(9,2)*t
 corr=(ddC+2*ddA*ddA)*E+2*ddA*ddD
 jpoint=Z+penalty(r)+R0[1]+Jr*t*t
 return dict(pointwise=up(jpoint),cross=up(corr),true_upper=up(jpoint+corr),negative=jpoint+corr<0,anchor_drift_right=up(Jr*t*t))
r=Q(1,25000)
T={str(t):bound(r,t) for t in [Q(0),Q(1,500),Q(1,200),Q(1,150),Q(1,140),Q(1,130),Q(1,120),Q(1,100),Q(1,50),Q(3,100),Q(1,25),Q(1,20)]}
assert T["1/120"]["negative"] and not T["1/100"]["negative"]
out=dict(scope='p1,p2 fixed in inherited broad product; p3,p4 integrated full. Original left and right coupled weights; all odds integrated restricted to six left caps and three right marked-support caps.',right_mark_odds=sorted(QR),right_anchor_mixed_interval=[str(-Q(up(-R0[0]))),up(R0[1])],liberated_full_Haar={'left_previously_frozen':50,'right_odds':87,'spectator_pins':2,'right_even':326},bounds_v2_v3=[str(v2),str(v3)],right_drift_constants={'C':str(Cr),'J':str(Jr)},E=E,left_radius=str(r),cases=T,source={str(p.relative_to(Path.cwd()) if p.is_absolute() else p):sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),C0,Fpath,Path('native48_orbit_shell_sixth_halves.json'),Path('ifleft74-cycle5-score/receipt.txt')]})
print(json.dumps(out,indent=2))
