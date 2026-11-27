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

def edges(v,ax,mod=False):
    h=cb(v,ax);d,t=Ds[v],Ds[h]
    sl,tl=classes(d),classes(t)
    sp=support(d,t,ax,sl,tl)
    return [[tuple(sorted(Counter_dict(a,b,sp).items())) for b,_ in tl] for a,_ in sl]
def Counter_dict(a,b,sp):
    c=Counter()
    for i,m,link in sp:c[a[i]+link-b[i]]+=m
    return c
from itertools import combinations
from math import isqrt
from fractions import Fraction as F
def printp():
 polys=Counter(); sig=set(); widths=Counter()
 for v,ax in product(range(16),range(4)):
    for row in edges(v,ax):
      for cc in row:
       sig.add(cc)
       if len(cc)==1: p=(3*W0*W0,)
       else:
         d=cc[-1][0]-cc[0][0];h=[0]*(d+1)
         h[0]=4*sum(w*w for _,w in cc)-W0*W0
         for (i,a),(j,b) in combinations(cc,2): h[j-i]+=8*a*b
         p=tuple(h)
       polys[p]+=1
 print('frame-class counts', [len(classes(d)) for d in Ds])
 print('records',sum(polys.values()),'predictors',len(sig),'polys',len(polys),'degree hist',Counter(len(p)-1 for p in polys))
 return polys
if __name__=='__main__':
 p=printp()
 import sympy as sp
 x=sp.symbols('x')
 fs={}
 zeros=signs=even=0
 for p0,num in p.items():
    if len(p0)==1:continue
    q=sp.Poly(sum(c*sp.chebyshevt(k,x) for k,c in enumerate(p0)),x)
    assert q.eval(0)!=0 and q.eval(1)!=0
    if all(c>=0 for c in q.all_coeffs()):continue
    for f,m in sp.factor_list(q)[1]:
        k=tuple(f.all_coeffs())
        if k not in fs: fs[k]=f.count_roots(0,1)
        n=fs[k]
        zeros+=n*num; signs+=n*num*(m%2);even+=n*num*(m%2==0)
 print('irreducible distinct',len(fs), 'distinct zero boundaries',sum(fs.values()),'weighted zeros and flips',zeros,signs,even,flush=True)
 assert (sum(fs.values()),zeros,signs,even)==(497,17832,17832,0)
 assert sum(p.values())==215296 and len(p)==7348
def moderate():
 S=2**36
 def floorS(n,d):
  m=isqrt((abs(n)*S)**2//d)
  return m if n>=0 else -m-1
 def mean(cc):
  cc4=[0]*4
  for k,c in cc:cc4[k%4]+=c
  a,b=cc4[0]-cc4[2],cc4[1]-cc4[3]
  d=a*a+b*b
  if 4*d>W0**2:return floorS(a,d),floorS(b,d)
  return a*S//W0,b*S//W0
 g0=g1=err=0; Q=2*S*S*T*T
 for v,ax in product(range(16),range(4)):
  h=cb(v,ax)
  if v>h: continue
  mt=(ax==1 and (CENTERS[v] in ((0,0,0,0),(3,0,0,0)) or CENTERS[h] in ((0,0,0,0),(3,0,0,0))))
  if mt: continue
  # Forward and reverse have both original bond offsets conditionally independent.
  E1=edges(v,ax); E2=edges(h,ax)
  for i,(_,p) in enumerate(classes(Ds[v])):
   for j,(_,r) in enumerate(classes(Ds[h])):
    a,b=mean(E1[i][j]);c,d=mean(E2[j][i])
    # Product includes anchor T only for temporal pairs (the other orientation anchor I).
    x=-(a*d+b*c) if ax==0 else a*c-b*d
    g0+=p*r*x
    # Two products, each using signed bins of width <=1 dyadic unit.
    err+=p*r*(4*S+2)
 L=F(16)+F(g0-err,Q); U=F(16)+F(g0+err,Q)
 zlo=F(693147180559,10**12)
 lower=sum(zlo**(2*k)*L**k/F(factorial(2*k)) for k in range(12))
 print('moderate: full tag/Haar moment',float(L),float(U),'K strict lower',float(lower),flush=True)
 assert F(2699161859,10**8)<L<U<F(2699161860,10**8) and lower>F(18333,1000)
 return L,U,lower
if __name__=='__main__':moderate()
