from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial,gcd,prod
N=43;R=21;T=N**4*24
X=tuple(product(range(-4,5),repeat=4)); ROLL=(1,4,10,16,19,16,10,4,1)
WT=tuple(prod(ROLL[x+4] for x in xs) for xs in X); W0=81**4
assert sum(WT)==W0
CENTERS=tuple(product((0,3),repeat=4))
Ds=tuple(tuple((a-b)%6 for a,b in zip((1,0,0,0),c)) for c in CENTERS)
def phase(t,d):return (t-d+5)//6
def cb(v,a):return v^(1<<(3-a))
@lru_cache(None)
def classes(d):
    out=Counter();null=(0,)*len(X)
    for mask in product((0,1),repeat=3):
        bef=tuple(i+1 for i,m in enumerate(mask) if m)
        aft=tuple(i for i in (1,2,3) if i not in bef)
        ap=prod(sum(r%6==d[i] for r in range(-R,R+1)) for i in aft)
        mul=factorial(len(bef))*factorial(len(aft))*N**len(bef)
        out[null]+=N*mul*(N**len(aft)-ap)
        gate=tuple(all(x[i]%6==d[i] for i in bef) for x in X)
        fx=tuple(phase(x[0],d[0]) for x in X)
        home=all(d[i]==0 for i in bef)
        for r0 in range(-R,R+1):
            s=phase(r0,d[0])
            h=(phase(0,d[0])-s)*home
            out[tuple(((a-s)*g-h) for a,g in zip(fx,gate))]+=mul*ap
    o=tuple(sorted((s,w) for s,w in out.items() if w))
    assert sum(w for s,w in o)==T
    return o
def support(d,h,ax,sl,tl):
    C={}
    for i,(xs,w) in enumerate(zip(X,WT)):
        p,q=phase(xs[0],d[0]),phase(xs[0],h[0])
        gates=tuple((xs[j]%6==d[j],xs[j]%6==h[j]) for j in (1,2,3))
        link=(phase(xs[0]+3,d[0])-p)*all(g[0] for g in gates) if ax==0 else 0
        key=(p,q,gates,link)
        if key not in C:C[key]=[i,0,link]
        else:
            oi=C[key][0]
            assert all(a[i]==a[oi] for a,_ in sl)
            assert all(a[i]==a[oi] for a,_ in tl)
        C[key][1]+=w
    o=tuple(tuple(v) for v in C.values())
    assert sum(a[1] for a in o)==W0
    return o

from fractions import Fraction as F
num=0; num_l1=0; mx=0; marks=[]
for v,ax in product(range(16),range(4)):
 marked=CENTERS[v] in ((0,0,0,0),(3,0,0,0)) and ax==1
 mn=0
 h=cb(v,ax);d,t=Ds[v],Ds[h]
 sl,tl=classes(d),classes(t); sp=support(d,t,ax,sl,tl)
 for a,m1 in sl:
  for b,m2 in tl:
   for i,m,link in sp:
    n=a[i]+link-b[i]
    mx=max(mx,abs(n))
    if marked:mn+=m1*m2*m*n*n
    else:
     num+=m1*m2*m*n*n
     num_l1+=m1*m2*m*abs(n)
 if marked:marks.append(F(mn,T*T*W0))
Q=F(num,T*T*W0); L=F(num_l1,T*T*W0)
print("sum effective physical defect count numbers",Q,float(Q),L,float(L),mx)

print("marks",marks,[float(a) for a in marks])
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
S=2**56
e=F(1,10**6); c=31*e; w=8*(e+3*e*e)
def fl(x):return x.numerator//x.denominator
def ce(x):return -fl(-x)
@lru_cache(None)
def ex(x):
 assert 0<=x<=128
 y=F(x)/128
 lo0=sum((-y)**k/factorial(k) for k in range(18))
 hi0=sum((-y)**k/factorial(k) for k in range(17))
 lo=fl(lo0*S);hi=ce(hi0*S)
 for j in range(7):
  lo=lo*lo//S;hi=(hi*hi+S-1)//S
 return F(lo,S),F(hi,S)
@lru_cache(None)
def sincos(t):
 t=F(t); assert 0<=t<=1
 smin=sum((-1)**j*t**(2*j+1)/factorial(2*j+1) for j in range(10))
 smax=smin+t**21/factorial(21)
 cmin=sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(10))
 cmax=cmin+t**20/factorial(20)
 return smin,smax,cmin,cmax
def arc(d):
 x=F(1,d)
 a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(20))
 return a,a+x**41/41
p,q=arc(5);r,s=arc(239)
PI0,PI1=16*p-4*s,16*q-4*r
# Reduce the exact Machin huge denominators to a tight validated rational bracket.
pil=F(3141592653589793,10**15);pih=F(3141592653589794,10**15)
assert pil<PI0<PI1<pih
PFlo=(1-22*e)**4; PFhi=(1+22*e)**4
def integrate(intervals, lower):
 # Multiply each conservative endpoint bin value by its exact bin length.
 W=F(0)
 for x,y in intervals:
  ts=[x]+[F(j,2000) for j in range(1,2000) if x<F(j,2000)<y]+[y]
  for a,b in zip(ts,ts[1:]):
   sla,sha,cla,cha=sincos(a);slb,shb,clb,chb=sincos(b)
   if lower:
    k=F(7,10)*(F(2341,100)*b*b+(F(184,10)*c+F(333,100))*b+62*c*c+F(283,100)*c)
    z=F(2,pih)*(b-a)*sla*sla*PFlo*(1-F(65,1000)*shb*shb)**2*ex(48*(1-clb)+w+k)[0]
   else:
    z=F(2,pil)*(b-a)*shb*shb*PFhi*min(F(4),1+5*b+5*c)*ex(48*(1-cha))[1]/(1-w)
   # Stop numerator denominator growth; round each positive bin outward at a common scale.
   W+=F(fl(S*z) if lower else ce(S*z),S)
 return W
h12=F(1,10**5); h6=F(2,10**6); h4=F(1,10**6)
Rlo=integrate([(0,pil/6-h12),(pih/6+h12,1)],True)
Rhi=integrate([(0,pih/6-h12),(pil/6+h12,1)],False)
tail=4*PFhi*ex(48*(1-sincos(F(1))[3]))[1]/(1-w)
from math import isqrt
rootlo=F(isqrt(3*10**30),10**15); roothi=rootlo+F(1,10**15)
BLo=F(10,100)*h12*ex(48*(1-rootlo/2))[0]+F(25,100)*h6*ex(F(24))[0]+F(338,1000)*h4*ex(F(48))[0]
BHi=F(20,100)*h12*ex(48*(1-roothi/2))[1]+F(46,100)*h6*ex(F(24))[1]+F(583,1000)*h4*ex(F(48))[1]
lo=Rlo+BLo; hi=Rhi+tail+BHi
print("residual [",float(Rlo),float(Rhi+tail),"] bands [",float(BLo),float(BHi),"] total",float(lo),float(hi))
assert Rlo>1000*BHi
print("tail",float(tail),float(tail/lo),"three band mass",float(BLo/hi),float(BHi/lo))

assert len(marks)==2 and max(marks)<F(1383,1000)
assert Q<F(2341,100) and L<F(92,10)
assert 2*F(1383,1000)<F(333,200)**2  # two marked root factors together have linear count factor <3.33
assert 12*21*43*7**4*e/2>8
assert F(723,10**6)<lo<hi<F(5156,10**6)
assert BHi/lo<F(45,10**7)
assert BLo/hi>F(3,10**7)
print("PASS true exhaustive nonflat conditional-row integral and rigorous anchor coverage fraction")

