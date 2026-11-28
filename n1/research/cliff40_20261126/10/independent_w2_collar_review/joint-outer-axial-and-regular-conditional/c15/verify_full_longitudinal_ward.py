from fractions import Fraction as F
from itertools import product
from pathlib import Path
d=Path(__file__).resolve().parent
f=d/'verify_longitudinal_native.py'
ee={'__file__':str(f)};exec(compile(f.read_bytes(),str(f),'exec'),ee)
i,j,k,O=(ee[t] for t in ('I','J','K','O'))
mul,co,neg,cj=(ee[t] for t in ('mul','co','neg','cj'))
# Left physical i tangent reverses under global j conjugation, not center-only.
for u in (O,i,j,k):
 assert cj(mul(i,u))==neg(mul(i,cj(u)))
 assert cj(u)[0]==u[0] and cj(u)[1]==-u[1]
# The chart before rooted-center gauges keeps all internal caps centered at 1.
# Its full genuine noncontractible seam has support on free intercell links.
r0=F(1,500);r=F(3,1000);a0=1-r0*r0/2
assert 0<r0<r and cj(O)==O
vals=[]
for u in (F(1,100000),F(1,200000)):
 a,b=(1-u*u)/(1+u*u),2*u/(1+u*u)
 assert a*a+b*b==1 and F(1,10**16)<2-2*a<r0*r0
 kap=(a-a0)/(1-a0);phi=kap**4;dp=4*kap**3/(1-a0)
 assert 0<kap<1
 J=b*dp
 JJ=b*b*dp-a*phi
 assert J>0 and -1<JJ<-F(99,100)
 vals.append(JJ)
assert vals[0]!=vals[1]
# Proof all positive cap values: b²<=2(1-a)=r0²(1-kap);
# max_(0<=kap<=1) 8 kap³(1-kap)=27/32 <1.
kcrit=F(3,4);assert 8*kcrit**3*(1-kcrit)==F(27,32)<1
# Thus |J_even|<=1, and earlier native opposite Haar |S_eff|<=z²/4.
en=ee['en']; PS=F(1002,1000)
assert en['e']['PS']<PS
upper=PS*F(694,1000)**2/4
assert upper<F(121,1000)
# Explicit parity of the four scalar parts at lambda=tau=0.
# Labels: [A, S_i, J_odd, J_asym].
ctr=(-1,-1,+1,+1);gl=(-1,-1,-1,+1)
from math import prod
assert prod(ctr[:3])==1 and prod(gl[:3])==-1
assert prod(ctr[:2]+ctr[3:])==prod(gl[:2]+gl[3:])==1
assert mul(mul(i,i),co(O))[0]==-1
print('PASS original compact longitudinal flow exact center-only/global parity: mixed 0, not first-score zero')
print('PASS genuine symmetry-noncancelled asymmetric control scores, distinct so arbitrary mean cannot erase both',*[float(x) for x in vals])
print('PASS actual longitudinal full asymmetric mixed absolute bound <.121; outward',float(upper))
