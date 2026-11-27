from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import isqrt,factorial,ceil
import json
V=1296; links=5184; cotree=links-V+1; assert cotree==3889
eta=F(1,41472); a=F(1,40); b=F(1,36)-F(1,10**5)
green=F(141200561,467026560)
assert b*b<=(1-2*eta)/V and b>a and (b-a)**2>=eta*green
delta=F(40,15552*4)
q=(F(1,36*4)/a+2*delta*72)**2
assert F(1,36*4)**2==2*eta
net=int(16/delta**2)
assert net**V*q.numerator**links*10**14767 < (4*q.denominator)**links*factorial(links)
assert ((4+eta)**2+4)**3888 <10**5059
# Exact reals for the free AP + spatial Fourier singular values.
lo=F(1732050807,10**9); hi=lo+F(1,10**9);assert lo*lo<3<hi*hi
ct=[hi/2,F(0),-lo/2,-lo/2,F(0),hi/2]
st2=[F(1,4),1,F(1,4),F(1,4),1,F(1,4)]
cs=[1,F(1,2),-F(1,2),-1,-F(1,2),F(1,2)]
W=2**16
floors=Counter()
for t,x,y,z in product(range(6),repeat=4):
    p=[cs[x],cs[y],cs[z]]
    a0=4-ct[t]-sum(p); assert a0>=0
    val=(a0*a0+st2[t]+sum(1-u*u for u in p))*W*W
    floors[F(isqrt(val.numerator//val.denominator),W)]+=1
assert sum(floors.values())==V
r=F(39,200)
t=F(1,2)-2*r/(1-r*r/4)
gamma=t*t/3-eta
assert 0<t<F(1,2) and gamma>0
assert r<F(1,4) and 4-r*r>F(198,100)**2
h=F(21,100)*r**3
jensen=8*6*cotree*F(3,10)*r*r
x=F(23,10)
assert sum(x**i/factorial(i) for i in range(41))+x**41/factorial(41)/(1-x/42)<10
cost=ceil(jensen/x)
assert cost==926
z=h**cotree
for sv,count in floors.items(): z*=max(gamma,sv-8*r-eta)**(6*count)
assert z>F(1,10**(9224-cost))
assert 14767-5059==9708
assert 9708-9224==484
assert F(1,10**9224)-F(1,10**9708)>F(1,10**9225)
print(json.dumps({"mass_cap":str(eta),"tree_fixed_cotree_links":cotree,"chord_cap":str(r),
    "AP_floor":str(gamma),"Haar_event_upper":"10^-14767","positive_abs_weight_lower":"10^-9224",
    "negative_abs_weight_upper":"10^-9708","signed_partition_lower":"10^-9225",
    "signed_over_absolute_lower":"1-2*10^-484",
    "scope":"original finite N6 beta8 unconditioned Wilson e^-8S native vacuum Pf; no Ward D/B or continuum claim"},indent=2))
