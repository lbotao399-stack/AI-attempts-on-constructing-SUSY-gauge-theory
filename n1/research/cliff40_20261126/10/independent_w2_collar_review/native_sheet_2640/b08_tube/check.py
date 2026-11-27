from fractions import Fraction as F
from math import log10
import json
N=36; Vs=N**3; eta=F(1,12*N**4); u=F(1,12000); S=2*u/(1+u*u); Mm=2-4*S*S
probe=F(17,5); ee=F(7,5)
def base(m):
 b=1+m; Z=1+(b+2)*b**35
 Y=lambda t:(((b+2)*b**(34-t)-b**(t-1))/(2*Z),((b+2)*b**(34-t)+b**(t-1))/(2*Z))
 yl,y0,yr=map(Y,(11,12,13))
 C=(4*(1+2*Mm)*y0[0],4*(2*Mm-1)*y0[1])
 T=(2*(yl[1]+yr[1]),-2*(yl[0]+yr[0]))
 B=tuple(4*(Mm*y-2*x) for x,y in zip(yl,yr))
 D=C[0]*T[1]-C[1]*T[0]
 P=B[0]*T[0]-B[1]*T[1]
 return C,T,B,D,P
def bound(r,m):
 d=2*r;e=F(39,2)*d*d;m0=1+m
 eb=m0**-2-1
 dt=4*ee*probe*e
 dc=4*(probe+S)*probe*e
 db=2*probe*e*(2*eb+4*S*S)
 C,T,B,D,P=base(m)
 pe=db*sum(map(abs,T))+dt*sum(map(abs,B))+2*db*dt
 de=dc*sum(map(abs,T))+dt*sum(map(abs,C))+2*dc*dt
 return D,P,pe,de
assert F(36)/(2-F(1,200))/(1-300*eta)<19
lo,hi=-3*eta/4,-eta/4
for r0 in (F(1,100),F(11,1000),F(12,1000),F(13,1000),F(14,1000),F(15,1000)):
 result=[bound(r0,m) for m in (lo,hi)]
r0=F(16,1000)
rows=[bound(r0,m) for m in (lo,hi)]
assert all(abs(P)>pe for D,P,pe,de in rows)
e=F(39,2)*(2*r0)**2; dc=4*(probe+S)*probe*e;dt=4*ee*probe*e
den_err=4*dc+12*dt+2*dc*dt
assert den_err<F(19,2)
print(json.dumps(dict(r=str(r0),tube_Haar_log10=2*Vs*log10(float(r0)),full_sheet_individual_variables=Vs,
 normalized_secondary_bound=float(den_err),D_hi_over_chart=float(-F(33,2)+den_err),
 rows=[dict(m=str(m),D_base=float(x[0]),P_base=float(x[1]),absolute_P_drift_upper=float(x[2]),
  conditional_P_interval=[float(x[1]-x[2]),float(x[1]+x[2])]) for m,x in zip((lo,hi),rows)],
 ambient_claim=False),indent=2))
