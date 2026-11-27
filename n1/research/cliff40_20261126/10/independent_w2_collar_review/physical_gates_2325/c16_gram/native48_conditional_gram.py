from fractions import Fraction as Q
from math import factorial,comb
import json
import native48_pilot as P
from native48_polymer import nb
def mom(i):
 if i%2:return Q(0)
 j=i//2
 return Q(factorial(2*j),4**j*factorial(j)*factorial(j+1))
def get(u,n=48,m=24):
 f=lambda j:Q(1,4**j*factorial(j)*factorial(j+1))
 e=lambda i:Q(u**i,factorial(i))
 h=sum(e(i)*f(j)*sum(comb(j,l)*50**(j-l)*(-14)**l*mom(i+l) for l in range(j+1)) for i in range(n+1) for j in range(m+1))
 hc=sum(e(i)*f(j)*Q(-14*j,21)*sum(comb(j-1,l)*50**(j-1-l)*(-14)**l*(mom(i+l)-mom(i+l+2)) for l in range(j)) for i in range(n+1) for j in range(1,m+1))
 ex=Q(3**7*7**(n+1),factorial(n+1))
 term=Q(16**(m+1),factorial(m+1)*factorial(m+2))
 hrad=3**8*ex+2*3**7*term
 hcrad=(14*3**8*ex+Q(2*3**7*14*(m+1),64)*term)/21
 assert h>hrad and hc+hcrad<0
 vals=[-7*u*a/b for a in (hc-hcrad,hc+hcrad) for b in (h-hrad,h+hrad)]
 return min(vals),max(vals)
cases=[((0,1),0,(4,5,5,3,1),-1),((1,2),1,(3,4,5,5,2),1)]
for (stripe,j,e,c) in cases:
 a,b=stripe;x=e[:4];y=nb(x,b,1)
 assert e[a]==4 and e[4]==b and P.R[j][e]==c
 spokes={t+(d,) for t in (x,y) for d in range(4)}|{nb(t,d,-1)+(d,) for t in (x,y) for d in range(4)}
 assert set(P.R[j])&spokes=={e}
a,b=get(7),get(-7)
assert a[0]>0>b[1]
print(json.dumps({'actual_probes':cases,'Hss_log_interval_aligned':[float(x) for x in a],'Hss_log_interval_antialigned':[float(x) for x in b],'signs_exact':True},indent=2))
