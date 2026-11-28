from pathlib import Path
from fractions import Fraction as Q
from math import comb
from hashlib import sha256
import json,csv
p0=Path('ifleft-right-p12caps/check.py')
s=p0.read_text()
exec(s[:s.rindex('r=Q(1,25000)')])
p=Path('ifleft74-cycle5/product/a145.csv')
denpath=Path('ifleft74-loop2/product/den.txt')
df=list(map(Q,denpath.read_text().split()))
D1,D2,D3=df[:145],df[145:194],df[194:]
assert len(D3)==13 and all(x>0 for x in df)
def sumI(aa):
 out=(Q(0),Q(0))
 for z in aa:out=a(out,z)
 return out
p=Path('ifleft-right-p1seg/scan.csv')
tape={}
for d0,side,*x in csv.reader(p.open()):
 side,d0=int(side),int(d0); vals=list(map(Q,x))
 tape[d0,side]=list(zip(vals[:8:2],vals[1:8:2]))
def rad(t):return (t[1]-t[0])/2
def profile(dom):
 # Extra decimal pad makes archived interval endpoints outward despite parse
 # of finite precision scientific representation.
 r=[]
 for lo,hi in zip(tape[dom,0],tape[dom,1]):
  r.append((min(lo[0],hi[0])-Q('1e-17'),max(lo[1],hi[1])+Q('1e-17')))
 B,A,C,D=r
 rA=rad(A);return rA,rad(C)+rA*rA/2,rad(D)+rA*rad(B)
# Thermal-current transport with every canonical guard and additional verified broad U radial shape transfer.
# Relative actual raw inner <1.404e-7, derivative <7.663e-5 (closure verify);
# shared g exact e/ek on canonical <= global same score checker;
# actual fifth path angular terms <=1.993e-8,7.174e-6.
e1,k1=Q('1.404e-7'),Q('7.663e-5')
e2,k2=Q('.000041801670'),Q('.001000066877')
e3,k3=Q('1.993e-8'),Q('7.174e-6')
e4,k4=Q('.000009994249'),Q('.000562736099')
# All defects unmarked with original normalized source caps 1,5,5,257/8
# when true marked fields explicit. Use sequential signed source profile transfer.
ls=[e/(1-e)for e in [e1,e2,e3,e4]]
cv=[Q(1154700539,10**9)*l+l*l for l in ls]
# Raw inner closure retains A<=5, Uk unrestricted and U<=30; covariance restores relative scores.
# For this transfer only pay broader raw A<=5, intrinsic Ak<=5, U<=30, E=694.
dA1=10*ls[0];dB1=2*694*ls[0]+k1/(1-e1);dM1=2*(5*694+5)*ls[0]+5*k1/(1-e1)
physA=dA1+sum(ls[1:])
physC=60*ls[0]+10*dA1+dA1*dA1+7*sum(ls[1:])
physD=dM1+694*dA1+5*dB1+dA1*dB1+sum(5*l+390*c+k/(1-e)for l,c,k,e in zip(ls[1:],cv[1:],[k2,k3,k4],[e2,e3,e4]))
def bound(dom,t):
 rA,rC,rD=profile(dom)
 r=Q(1,25000);pwidth=Q(1,50000)
 ex=Q(7,4)*r;l0=ex/(1-2*ex);cp0=Q(1154700539,10**9)*l0+l0*l0
 lp=pwidth/(1-2*pwidth);cp=Q(1154700539,10**9)*lp+lp*lp
 DA=rA+physA+l0+Q(15,4)*t+lp+2*pwidth
 DC=rC+physC+7*l0+Cr*t*t+7*lp+Q(19,2)*pwidth
 DD=rD+physD+5*l0+382*cp0+36*r+Q(9,2)*t+5*lp+382*cp+(Q(9,2)+Q(382,4)+24+Q(33,2))*pwidth
 err=(DC+Q(1154700539,10**9)*DA*DA)*E+2*DA*DD
 j=Z+penalty(r)+R0[1]+Jr*t*t
 x=Q(1,2)+Q(3,2*dom)
 u1=(x*x-1)/(x*x+1)
 return dict(p1_radial_interval=['-3/5',str(u1)],p1_width=str(u1+Q(3,5)),right_cap=str(t),score_radii=[up(v) for v in [rA,rC,rD]],upper=up(j+err),covariance=up(err),passes=j+err<0)
out={str(d0):{str(t):bound(d0,t)for t in [Q(1,250),Q(1,350),Q(1,500)]}for d0 in [1024,512,256]}
assert out['512']['1/250']['passes']
out["sha"]={str(f.relative_to(Path.cwd()) if f.is_absolute() else f):sha256(f.read_bytes()).hexdigest() for f in [Path(__file__),p,Path('ifleft-right-p1seg/scan.cpp'),Path('ifleft-right-radial-full/receipt.json'),Path('ifleft74-cycle5/product/a145.csv'),Path('ifleft74-loop2/product/den.txt')]}
print(json.dumps(out,indent=2))
