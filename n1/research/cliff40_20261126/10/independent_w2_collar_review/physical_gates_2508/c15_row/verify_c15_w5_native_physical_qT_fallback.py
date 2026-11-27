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
            out[tuple(((a-s)*g-h)%4 for a,g in zip(fx,gate))]+=mul*ap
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
counts=Counter()
margin=None
def matrix(v,ax):
    global margin
    h=cb(v,ax);d,t=Ds[v],Ds[h]
    sl,tl=classes(d),classes(t)
    sp=support(d,t,ax,sl,tl)
    marked=(CENTERS[v] in ((0,0,0,0),(3,0,0,0)) and ax==1)
    out=[]
    for a,_ in sl:
      row=[]
      for b,_ in tl:
        cnt=[0]*4
        for i,m,link in sp:cnt[(a[i]+link-b[i])%4]+=m
        x,y=cnt[0]-cnt[2],cnt[1]-cnt[3]
        det=4*(x*x+y*y)-W0*W0
        assert det!=0
        counts[int(det>0)]+=1
        margin=min(margin,abs(det)) if margin is not None else abs(det)
        if det>0:
           g=gcd(x,y); row.append((1,(y if marked else x)//g,(x*x+y*y)//(g*g)))
        else:
           P=cnt[(1 if marked else 0)];M=cnt[(3 if marked else 2)]
           row.append((0,2*W0+2*P-M,2*W0)) # true mean 2^r
      out.append(row)
    return out,marked
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import numpy as np
S=2**23
zl=2*sum(F(1,3)**(2*k+1)/(2*k+1) for k in range(24))
zh=zl+2*F(1,3)**49/(49*(1-F(1,9)))
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
exp_tail=F(7,10)**17/factorial(17)/(1-F(7,180))
def expc(x):
 assert abs(x)<F(7,10)
 q=sum(x**j/factorial(j) for j in range(17))
 return q-exp_tail,q+exp_tail
def expr(x):
 n=0
 while abs(x)>=F(7,10):x/=2;n+=1
 a,b=expc(x)
 return a**(2**n),b**(2**n)
@lru_cache(None)
def factor(key,marked):
 typ,a,b=key
 sc=(1 if marked else 2)
 if typ==0:
  l=u=F(a,b*sc)
 else:
  U=2**36
  v=isqrt(b*U*U)
  x,y=sorted((F(a*U,v),F(a*U,v+1)))
  low=min(x*zl,x*zh,y*zl,y*zh); high=max(x*zl,x*zh,y*zl,y*zh)
  l,u=expc(low)[0]/sc,expc(high)[1]/sc
 return floor(S*l),ceil(S*u)
def imul(x,y,upper=False):
 # Nonnegative fixed-point matrix product, each accumulation exact int64.
 assert x.min()>=0 and y.min()>=0
 assert int(x.max())*int(y.max())*x.shape[1] < 2**62
 return (x@y+(S-1 if upper else 0))//S
def had(x,y,upper=False):
 assert x.min()>=0 and y.min()>=0 and int(x.max())*int(y.max())<2**62
 return (x*y+(S-1 if upper else 0))//S
def normalize(lo,hi):
 a=lo.sum();b=hi.sum()
 return S*lo//b,(S*hi+a-1)//a
def groups(dims):
 a,b=dims; rem=set(range(16)); out=[]
 while rem:
  x=min(rem); y=cb(x,a); w=cb(x,b); t=cb(y,b)
  out.append((x,y,t,w)); rem-=set(out[-1])
 return out
def plane(dims,power,need_marg=False):
 outlo=outhi=F(1); marg={}
 for c in groups(dims):
  a,b=dims
  Bl=[]; Bu=[]
  for v,i in zip(c,(a,b,a,b)):
   w=cb(v,i); l,u=pair_bounds(v,i)
   if power==2:l=had(l,l);u=had(u,u,True)
   Bl.append(had(l,WL[w][None,:])); Bu.append(had(u,WU[w][None,:],True))
  def cyc(k):
   L=Bl[k:]+Bl[:k];U=Bu[k:]+Bu[:k]
   return np.diag(imul(imul(imul(*L[:2]),L[2]),L[3])),np.diag(imul(imul(imul(*U[:2],True),U[2],True),U[3],True))
  a0,b0=cyc(0);outlo*=F(int(a0.sum()),S);outhi*=F(int(b0.sum()),S)
  if need_marg:
   for k,v in enumerate(c):marg[v]=normalize(*cyc(k))
 return outlo,outhi,marg
@lru_cache(None)
def loglower(k):
 assert k>0
 x=F(k,S); shift=0
 while x<1:x*=2;shift-=1
 while x>=2:x/=2;shift+=1
 y=(x-1)/(x+1)
 l=2*sum(y**(2*i+1)/(2*i+1) for i in range(9))
 l+=shift*(zh if shift<0 else zl)
 return floor(l*S)
def lower_cross(dims,marg):
 acc=0
 for a,i in product(range(16),dims):
  b=cb(a,i)
  if b<a:continue
  fl,fu=pair_bounds(a,i); al,au=marg[a]; bl,bu=marg[b]
  for j,k in product(range(len(al)),range(len(bl))):
   u=loglower(int(fl[j,k]))
   if u>=0:acc+=u*int(al[j])*int(bl[k])
   else:acc+=u*int(au[j])*int(bu[k])
 return F(acc,S**3)
keys=set(); Lmat={}; Umat={}
for v,ax in product(range(16),range(4)):
 rows,m=matrix(v,ax)
 A=np.array([[factor(key,m) for key in row] for row in rows],dtype=np.int64)
 Lmat[v,ax]=A[:,:,0]; Umat[v,ax]=A[:,:,1]
 keys.update(key for row in rows for key in row)
assert len(keys)==2611
WL=[np.array([w*S//T for x,w in classes(d)],dtype=np.int64) for d in Ds]
WU=[np.array([(w*S+T-1)//T for x,w in classes(d)],dtype=np.int64) for d in Ds]
assert all(len(w)==30 for w in WL)
@lru_cache(None)
def pair_bounds(v,i):
 h=cb(v,i)
 return had(Lmat[v,i],Lmat[h,i].T),had(Umat[v,i],Umat[h,i].T,True)
# True full fixed-output K/K0 by two-dimensional forest/cycle blocks.
P=(2,3); Q=(0,1)
mp,_,mrs=plane(P,1,True)
lo=mp*expr(lower_cross(Q,mrs))[0]
P=(0,2); Q=(1,3)
u2=plane(P,2)[1]*plane(Q,2)[1]
assert lo>F(4894,10000)
assert u2<F(5152,10000)**2
print("PASS full genuine fallback K(T)/K(I) enclosure",(float(lo),u2**.5),"classified keys",len(keys))

print("actual strict normalized Best squared margin",float(F(margin,4*W0**2)),"counts",counts)

assert counts=={1:56592,0:1008}
assert F(margin,4*W0**2)>F(47,10000)
a=F(1,10**6)
assert 62*a<F(margin,4*W0**2)
b=3968*F(7,10)*a
assert F(4894,10000)*(1-b)>F(488,1000)
assert F(5152,10000)/(1-b)<F(517,1000)
print("PASS native axial fallback and strict local Best/fallback selection at physical quarter turn")

