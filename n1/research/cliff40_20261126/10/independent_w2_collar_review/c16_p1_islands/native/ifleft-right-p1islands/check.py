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
p=Path('ifleft-right-p1islands/scan.csv')
tape={}
for aa,bb,d0,side,*x in csv.reader(p.open()):
 side,d0=int(side),int(d0);vals=list(map(Q,x));tape[Q(int(aa),int(bb)),d0,side]=list(zip(vals[:8:2],vals[1:8:2]))
def rad(t):return (t[1]-t[0])/2
def midpoint(t):return (t[1]+t[0])/2
def profile(offset,dom):
 r=[]
 for lo,hi in zip(tape[offset,dom,0],tape[offset,dom,1]):
  r.append((min(lo[0],hi[0])-Q('1e-17'),max(lo[1],hi[1])+Q('1e-17')))
 B,A,C,D=r
 rA=rad(A);rC=rad(C)+rA*rA/2;rD=rad(D)+rA*rad(B)
 return (midpoint(A),midpoint(C)+rA*rA/2,midpoint(D)),(rA,rC,rD)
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
def bound(offset,dom,t):
 centers,(rA,rC,rD)=profile(offset,dom)
 r=Q(1,25000);pwidth=Q(1,50000)
 ex=Q(7,4)*r;l0=ex/(1-2*ex);cp0=Q(1154700539,10**9)*l0+l0*l0
 lp=pwidth/(1-2*pwidth);cp=Q(1154700539,10**9)*lp+lp*lp
 DA=rA+physA+l0+Q(15,4)*t+lp+2*pwidth
 DC=rC+physC+7*l0+Cr*t*t+7*lp+Q(19,2)*pwidth
 DD=rD+physD+5*l0+382*cp0+36*r+Q(9,2)*t+5*lp+382*cp+(Q(9,2)+Q(382,4)+24+Q(33,2))*pwidth
 err=(DC+Q(1154700539,10**9)*DA*DA)*E+2*DA*DD
 j=Z+penalty(r)+R0[1]+Jr*t*t
 def u(q):
  x=Q(1,2)+Q(3,2)*q
  return (x*x-1)/(x*x+1)
 def rr(center,delta,extra=Q(0)):return [-Q(up(-center+delta)),Q(up(center+delta+extra))]
 # Cell-level source moments of the actual integrated law, need the cell
 # thermal mean B separately to combine nonadjacent independently certified cells.
 A,C,D=centers
 integrated=[rr(A,DA),rr(C,DC,DA*DA),rr(D,DD+DA*E)]
 return dict(p1_q_interval=[str(offset),str(offset+Q(1,dom))],p1_radial_interval=[str(u(q))for q in [offset,offset+Q(1,dom)]],p1_width=str(u(offset+Q(1,dom))-u(offset)),right_cap=str(t),score_radii=[up(v) for v in [rA,rC,rD]],upper=up(j+err),covariance=up(err),passes=j+err<0,integrated_ACD_common_right_C_shift_removed=[[str(z)for z in R]for R in integrated])
pairs=[(Q(1,2),256),(Q(3,4),256),(Q(3,4),128)]
out={f'{q}:{d}':bound(q,d,Q(1,250)) for q,d in pairs}
assert out['1/2:256']['passes'] and out['3/4:128']['passes']
# Exact two-cell posterior join: A is the q=1/2 cell, B the narrow q=3/4 cell.
X,Y=out['1/2:256'],out['3/4:256']
def jointgap(k):
 x=[list(map(Q,v))for v in X['integrated_ACD_common_right_C_shift_removed']][k]
 y=[list(map(Q,v))for v in Y['integrated_ACD_common_right_C_shift_removed']][k]
 return tuple(sub(x,y))
a0,a1=jointgap(0);c0,c1=jointgap(1);d0,d1=jointgap(2)
assert 0<a0<a1 and a1*a1<c0<c1
base=max(Q(X['upper']),Q(Y['upper']))
g=base+Q(1,4)*(45*(c1+a1*a1)+2*a1)
assert g<0
obstruction=E*c0/2
assert obstruction>150
out['between_cell_gate_only']=dict(mass_formula='w=ZA/(ZA+ZB), correction w*(1-w)*(DeltaC*DeltaB+2*DeltaA*DeltaD+(1-2*w)*DeltaA^2*DeltaB)',delta_A=[str(a0),str(a1)],delta_C=[str(c0),str(c1)],known_broad_delta_D=[str(d0),str(d1)],missing_B_gap=True,sufficient_if_abs_delta_B_le_45_and_abs_delta_D_le_1_upper=up(g),sufficient_if_delta_B_nonpositive_and_delta_D_nonpositive_upper=up(base),common_envelope_lower_due_to_C_gap=str(obstruction),certifies_union=False)
out["sha"]={str(f.relative_to(Path.cwd()) if f.is_absolute() else f):sha256(f.read_bytes()).hexdigest() for f in [Path(__file__),p,Path('ifleft-right-p1islands/scan.cpp'),Path('ifleft-right-radial-full/receipt.json'),Path('ifleft74-cycle5/product/a145.csv'),Path('ifleft74-loop2/product/den.txt')]}
print(json.dumps(out,indent=2))
