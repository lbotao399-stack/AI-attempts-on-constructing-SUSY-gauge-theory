from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from pathlib import Path
from math import sqrt
import json, cmath
# Reuse original exact repaired negative bin coefficient enclosures.
from e07_retained_bin_budget import bins,pi,mw,series
j=json.loads(Path('e07_outer_anisotropic_ports.json').read_text())
q=j['true_marked_plaquette'][0]
k=j['active'].index(q); assert k==8
t=F(k+1,37); x=(1-t*t)/(1+t*t); y=2*t/(1+t*t)
assert x*x+y*y==1 and .4<float(y)<.5
# Paired tests retained finite coefficient conventions:
# normalized negative c_n times (n+1) × native W8 mass = original actual |a_n|.
e8=series(F(8))
Wlo=F(mw[0],e8[1]); Whi=F(mw[1],e8[0])
# D/dtheta (exp[8(cos theta-1)] * P(cos,sin)):
# P -> -sin ∂x P + cos ∂s P -8 sin P.
P={(0,1):1}; polys=[P]
for k in range(12):
 Q={}
 def add(key,n):Q[key]=Q.get(key,0)+n
 for (a,b),n in P.items():
  if a:add((a-1,b+1),-a*n)
  if b:add((a+1,b-1),b*n)
  add((a,b+1),-8*n)
 P={key:v for key,v in Q.items()if v}
 polys.append(P)
slo=F('.86602540378443864676372317075293618347');shi=F('.86602540378443864676372317075293618348');assert slo*slo<F(3,4)<shi*shi
exp4=series(F(4)); fl,fh=1/exp4[1],1/exp4[0]
B=[]
for P in polys:
 # 2**a integer - preserve Q.
 pl=sum(F(v,2**a)*z**b for (a,b),v in P.items()for z in [slo if v>=0 else shi])
 pu=sum(F(v,2**a)*z**b for (a,b),v in P.items()for z in [shi if v>=0 else slo])
 cand=[a*b for a in (pl,pu)for b in (fl,fh)]
 B.append((min(cand),max(cand)))
cs=[1,F(1,2),F(-1,2),-1,F(-1,2),F(1,2)]
sn=[0,1,1,0,-1,-1]
L=10 # integration by parts order, enough for a useful tail
# Bound derivative L on cutoff half: |cos|,|sin|<=1, exp<=e^-4, interval <= pi.
P=polys[L]; tailInt=sum(map(abs,P.values()))*fh*pi[1]
N=146 # existing n<=144 => m=n+1<=145
errSign=sum(max(map(abs,B[j]))/N**j for j in range(1,L))+tailInt/N**(L-1)
print('actual cutoff eventual sign margin leading/remaining',float(B[0][0]/2),float(errSign))
assert errSign < B[0][0]/2
# All basis derivatives at π give zero boundary sine/cos factors:
# even derivatives zero by sine oddness, odd multiplied sin(mπ).
phase_signs=[1,-1,-1,1,1,-1,-1,1,1,-1]
# first finite block: exact character recurrence at rational anchor (uses no trigonometric round-off).
mchars=[F(1),2*x]
for k in range(2,145):mchars.append(2*x*mchars[-1]-mchars[-2])
low=F(0);high=F(0)
for k,(a,b) in bins.items():
 z=[(k+1)*c*W*mchars[k]for c in (a,b)for W in (Wlo,Whi)]
 low+=min(z);high+=max(z)
# Original coefficients beyond n=144: exactly negative only for m mod6 in 2,3,4.
# Accumulate each inverse power derived by parts with complex recurrence.
M=1<<18
mid=[float((lo+hi)/2)for lo,hi in B]
Z=complex(float(x),float(y)); v=complex(1.,0.)
st=0.; asum=0.
for m in range(1,M+1):
 v*=Z
 if m<N or m%6 not in (2,3,4):continue
 c=0.
 for a in range(L):
  trig=float(cs[m%6]) if a%2==0 else sn[m%6]*float((slo+shi)/2)
  c+=phase_signs[a]*mid[a]*trig/m**(a+1)
 iz=-c*v.imag
 st+=iz; asum+=abs(iz)
st*=float(F(2,1)/((pi[0]+pi[1])/2*y))
# Remaining asymptotic series: each exact arithmetic progression partial sum
# <= 2/|1-Z^6|. Bound the true rational denominator directly.
C=complex(1.,0.)
z0,z1=F(1),F(0)
for _ in range(6):z0,z1=z0*x-z1*y,z0*y+z1*x
assert (1-z0)**2+z1*z1>F(19,10)**2
radDir=sum(F(3)*F(2,1)/F('1.9')*max(map(abs,B[a]))/M**(a+1)for a in range(L))
radIBP=tailInt/((L-1)*(N-1)**(L-1))
# All c_n cuts already have exact signs; use unit-complex worst-case
# recurrence error <= m*2e-15/(1-m*2e-15) with checked |z|=1.
# Above expression bounds per-step complex roundoff + rational conversion.
capc=sum(max(map(abs,B[a]))/N**a for a in range(L))
radRound=F('2.1e-15')*M*capc+F('1e-11') # powers, 10-term sum and accumulator
fac=F(2,1)/(pi[0]*y)
rd=fac*(radDir+radIBP+radRound)
lo=low+F(str(st))-rd;hi=high+F(str(st))+rd
print('actual marked w index, q0, |q_vec|',j['active'].index(q),float(x),float(y))
print('masked actual H interval',float(lo),float(hi),'finite retained+asymp',float((low+high)/2),st,'rad dir,parts,round',float(fac*radDir),float(fac*radIBP),float(fac*radRound))
assert lo*hi>0
wrexp=8*(1-x)
eR=series(wrexp)
facH=[a*b for a in (lo,hi)for b in eR]
print('actual H / original uncut marked Wilson interval',float(min(facH)),float(max(facH)))
def outward(a,b,p=18):
 scale=10**p
 lo=(a*scale).numerator//(a*scale).denominator
 hi=-(-(b*scale).numerator//(b*scale).denominator)
 return [str(F(lo,scale)),str(F(hi,scale))]
p0=json.loads(Path('e07_whole_angle_directed.json').read_text())
sign=[F(c)for c in p0['whole_angle_six_raw_sum']]
signed=[a*b for a in sign for b in facH]
assert max(signed)<0 and lo>0
print('actual H-weighted six complete circles common physical frozen Pf units',float(min(signed)),float(max(signed)))
outrows=[]
for d0 in p0['sheets']:
 rr=[F(s)for s in d0['ratio']]
 val=[a*b for a in rr for b in facH]
 outrows.append(dict(case=d0['case'],true_H_conditional_ratio=outward(min(val),max(val),30)))
 print('H-weighted conditional full angle',d0['case'],float(min(val)),float(max(val)))
receipt=dict(six_H_raw_sum=outward(min(signed),max(signed),42),sheets=outrows,marked_rational_quaternion=[str(x),'0','0',str(y)],H=outward(lo,hi),H_over_uncut=outward(min(facH),max(facH)),certified_tail_first_m=N,terminal_m=M)
Path('e07_marked_actual_H.json').write_text(json.dumps(receipt,indent=2))
