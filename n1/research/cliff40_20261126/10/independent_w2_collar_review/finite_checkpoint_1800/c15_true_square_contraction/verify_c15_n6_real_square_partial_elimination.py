from fractions import Fraction as F
from math import isqrt,factorial
from itertools import product
from functools import lru_cache
from pathlib import Path
from runpy import run_path
from time import monotonic
P=Path(__file__).resolve().parent
g=run_path(str(P/"verify_c15_n6_axial_factor_quotient_v2.py"))
s=10**23
def I(q):
    q=F(q)*s
    lo=q.numerator//q.denominator
    return (lo,lo+(q.numerator%q.denominator!=0))
one=(s,s);zero=(0,0)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    aa,ab,ba,bb=a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]
    return min(aa,ab,ba,bb)//s,-(-max(aa,ab,ba,bb)//s)
def div(a,b):
    assert b[0]>0
    v=(F(s*a[i],b[j]) for i in (0,1) for j in (0,1))
    vs=list(v); A,B=min(vs),max(vs)
    return A.numerator//A.denominator,-(-B.numerator//B.denominator)
def pmul(a,b):return mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))
def padd(a,b):return add(a[0],b[0]),add(a[1],b[1])
def xpow(x,n):
    out=one
    for i in range(n):out=mul(out,x)
    return out
def exp02(x):
    assert 0<=x[0]<=x[1]<=2*s
    t=ans=one
    for n in range(1,41):
        t=mul(mul(t,x),I(F(1,n)))
        ans=add(ans,t)
    tail=F(2**41,factorial(41))/(1-F(2,42))
    return (ans[0],ans[1]+I(tail)[1])
@lru_cache(None)
def atom(a):
    sg,n,d=a
    x=isqrt((n*s*s)//d)
    r=(x,x+1) if sg>=0 else (-x-1,-x)
    if n==d:r=(sg*s,sg*s)
    elif n==0:r=zero
    y=exp02(add(one,r))
    return y,mul(y,r)
@lru_cache(None)
def leaf(key):
    o=(zero,zero)
    for a,w in key:
        fac=I(F(w,g["W0"]))
        v,j=atom(a)
        o=padd(o,(mul(v,fac),mul(j,fac)))
    return o

# Real source fixture: 8 retained positive labels around one square, all terminals I.
vset=(0,4,8,12)
active=tuple((v,a) for v in vset for a in (0,1))
start=monotonic()
factors=[]
for v,a in active:
    vs=g["cb"](v,a); mat=g["edge"](v,a)[0][1]
    factors.append(((v,vs),{(i,j):leaf(mat[i][j]) for i in range(58) for j in range(58)}))
for v in vset:
    cc=g["classes"](g["Ds"][v])
    factors.append(((v,),{(i,):(I(F(w,g["T"])),zero) for i,(_,w) in enumerate(cc)}))
print("REAL 58-class square factors built in",round(monotonic()-start,3),"s; exact trace atoms",atom.cache_info().currsize,flush=True)
def bucket(fs,order,evidence=None):
  rows=0;peak=0
  fs=list(fs)
  for v in order:
    use=[(sc,t) for sc,t in fs if v in sc]
    fs=[(sc,t) for sc,t in fs if v not in sc]
    sc=tuple(sorted(set().union(*(x for x,_ in use)))); i=sc.index(v)
    peak=max(peak,len(sc)-1)
    others=sc[:i]+sc[i+1:]
    loc=[(tuple(sc.index(q) for q in kk),t) for kk,t in use]
    acc={}
    domain=[(evidence[q],) if evidence and q in evidence else range(58) for q in sc]
    for x in product(*domain):
      row=x[:i]+x[i+1:]
      a=(one,zero)
      for sel,t in loc:a=pmul(a,t[tuple(x[q] for q in sel)])
      acc[row]=padd(acc.get(row,(zero,zero)),a);rows+=1
    fs.append((others,acc))
  a=(one,zero)
  for sc,t in fs:
    assert not sc
    a=pmul(a,t[()])
  return a,rows,peak
a,n,w=bucket(factors,vset)
print("real primary contraction",n,"rows width",w,"seconds",round(monotonic()-start,3),flush=True)
b,n1,w1=bucket(factors,vset[::-1])
assert all(x[0]<=y[1] and y[0]<=x[1] for x,y in zip(a,b))
a=tuple((max(x[0],y[0]),min(x[1],y[1])) for x,y in zip(a,b))
# Known full SU2 normalization from existing independent exact Bessel verifier.
cal=run_path(str(P/"verify_c15_n6_exact_terminal_plaquette_total.py"))
def en(l,h):return I(l)[0],I(h)[1]
Z=en(cal["z0"],cal["z1"])
m=en(cal["m0"],cal["m1"])
Zs=mul(exp02(one),Z)
norm=xpow(Zs,8)
W,J=div(a[0],norm),div(a[1],norm)
Wz=sub(J,mul(mul(I(8),m),W))
S=div(Wz,W)
def dec(x):
    return tuple(("-" if v<0 else "")+str(abs(v)//s)+"."+str(abs(v)%s).zfill(23) for v in x)
for lab,v in (("W",W),("W_z",Wz),("W_z/W",S)):
    print(lab,dec(v),"width numerator units",v[1]-v[0])
assert W[0]>0 and Wz[0]>0
assert all(v[1]-v[0]<10**9 for v in (W,Wz,S))
print("TWO ORDERS concordant; retained labels 8, genuinely Haar-marginalized labels 56; no fine integration.")
