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
S={};allZ={}
for key,_,__,*fra in csv.reader(p.open()):
 i,j,k,v=key.split('-')
 if v!='z':continue
 i,j,k=map(int,(i,j,k))
 allZ[i,j,k]=(Q(fra[0]),Q(fra[1]))
 if i==0:S[j,k]=list(zip(*[iter(map(Q,fra))]*2))
assert len(allZ)==145*49*13 and len(S)==49*13
def reciprocal(kk, go):return sumI(scalar(go(k),(-1)**(12-k)*comb(12-kk,k-kk))for k in range(kk,13))
def tape(side):
 def grab(i,j,k):return reciprocal(k,lambda kk:allZ[i,j,kk]) if side else allZ[i,j,k]
 high=max(grab(i,j,k)[1]/(D1[i]*D2[j]*D3[k]) for i,j,k in allZ)
 out=[]
 for k in range(13):
  h=[]
  for ix in range(6):
   z=sumI(scalar(reciprocal(k,lambda kk:S[j,kk][ix]) if side else S[j,k][ix],Q(comb(48,j),2**48))for j in range(49))
   # Reconstruct the exact parent's globally normalized tensor Taylor fit guard
   # and coherently restrict both radial coordinates before normalized ratios.
   pad=Q('1.03e-9')*high*D1[0]*D3[k]*sum(D2[j]*Q(comb(48,j),2**48)for j in range(49))
   h.append(a(z,(-pad,pad)))
  assert h[0][0]>0
  out.append([d(x,h[0])for x in h[1:5]])
 return out
T=tape(0)+tape(1)
span=[(min(x[j][0] for x in T),max(x[j][1] for x in T))for j in range(4)]
A0,C0,D0=None,None,None
# Weight changes within broad angle use shared fixed anchors, so all pointwise ratios
# stay in interval hull, not a mean of conditional responses.
B,A,M,U=span
C=sub(U,m(A,A));D=sub(M,m(A,B))
def rad(t):return (t[1]-t[0])/2
rA,rC,rD=map(rad,[A,C,D])
# Thermal-current transport from actual criterion pinned limits, only canonical u2 (no U radial transfer).
# Relative actual raw inner <1.404e-7, derivative <7.663e-5 (closure verify);
# shared g exact e/ek on canonical <= global same score checker;
# actual fifth path angular terms <=1.993e-8,7.174e-6.
e1,k1=Q('1.404e-7'),Q('7.663e-5')
e2,k2=Q('.000041801670'),Q('.001000066877')
e3,k3=Q('1.993e-8'),Q('7.174e-6')
# All defects unmarked with original normalized source caps 1,5,5,257/8
# when true marked fields explicit. Use sequential signed source profile transfer.
ls=[e/(1-e)for e in [e1,e2,e3]]
cv=[Q(1154700539,10**9)*l+l*l for l in ls]
# Raw inner closure retains A<=5, Uk unrestricted and U<=30; covariance restores relative scores.
# For this transfer only pay broader raw A<=5, intrinsic Ak<=5, U<=30, E=694.
dA1=10*ls[0];dB1=2*694*ls[0]+k1/(1-e1);dM1=2*(5*694+5)*ls[0]+5*k1/(1-e1)
physA=dA1+sum(ls[1:])
physC=60*ls[0]+10*dA1+dA1*dA1+7*sum(ls[1:])
physD=dM1+694*dA1+5*dB1+dA1*dB1+sum(5*l+390*c+k/(1-e)for l,c,k,e in zip(ls[1:],cv[1:],[k2,k3],[e2,e3]))
# Left six, right three, additional true positive shape width.
r=Q(1,25000);t=Q(1,250);pwidth=Q(1,50000)
ex=Q(7,4)*r;l0=ex/(1-2*ex);cp0=Q(1154700539,10**9)*l0+l0*l0
lp=pwidth/(1-2*pwidth);cp=Q(1154700539,10**9)*lp+lp*lp
DA=rA+physA+l0+Q(15,4)*t+lp+2*pwidth
DC=rC+physC+7*l0+Cr*t*t+7*lp+Q(19,2)*pwidth
DD=rD+physD+5*l0+382*cp0+36*r+Q(9,2)*t+5*lp+382*cp+(Q(9,2)+Q(382,4)+24+Q(33,2))*pwidth
err=(DC+2*DA*DA)*E+2*DA*DD
j=Z+penalty(r)+R0[1]+Jr*t*t
assert j+err<Q('-4.4')
assert Q(3,5)+pwidth/4<Q(5,8)
# In p2 radial band |u+3/5|<=tau/4: |r'(u)|<=1, so radial-only chord <=tau/2.
assert 2*Q(5,8)**2<1
print(json.dumps(dict(scope='actual full p2 S2 independent direction on band at p1 one-sided cap near the common physical source axis; all 168 odd variables integrated over restricted support',p1_center=['-3/5','(4/5)n'],p1_radius=str(pwidth),p1_real_lower='-3/5',p2_real_band_half_width=str(pwidth/4),p2_radial_center='-3/5',p2_direction='entire S2, both hemispheres',left_six_radius=str(r),right_three_radius=str(t),finite_deviations=[up(x) for x in [rA,rC,rD]],true_transport_deviations=[up(x) for x in [physA,physC,physD]],covariance_upper=up(err),mixed_upper=up(j+err),passes=j+err<0,sha={str(f.relative_to(Path.cwd()) if f.is_absolute()else f):sha256(f.read_bytes()).hexdigest()for f in [Path(__file__),p0,p,denpath,Path('ifleft74-cycle5/check.py'),Path('ifleft74-cycle5-score/receipt.txt')]}),indent=2))
