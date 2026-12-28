import itertools
from collections import defaultdict
# Integer r0,r1,r2 coefficients: for perpendicular helicity r1 is i times integer.
# A tuple (i, two times midpoint) is the true oriented link position.
def clov(i,j,perp):
    out=defaultdict(lambda:[0,0,0])
    A=lambda x,k: -x[1] if k==0 else -x[2] if k==3 else 0
    for si in (-1,1):
      for sj in (-1,1):
        x=[0]*4;pref=0;lst=[]
        for k,s in ((i,si),(j,sj),(i,-si),(j,-sj)):
          if s==1:
            low=x.copy();th=pref;pref+=A(low,k);x[k]+=1
          else:
            x[k]-=1;low=x.copy();pref-=A(low,k);th=pref
          lst.append((k,s,low,th))
        for k,s,low,th in lst:
          r=tuple(2*low[a]+int(a==k) for a in range(4)); w=s*si*sj
          z=2*th-pref
          v=(2*w,2*w*z,-w*z*z) if perp else (2*w,0,-w*pref*pref)
          for a in range(3):out[k,r][a]+=v[a]
    return out
def combo(a,b,sg):
    return {r:[a.get(r,[0,0,0])[j]+sg*b.get(r,[0,0,0])[j] for j in range(3)] for r in a.keys()|b.keys()}
T=defaultdict(int)
for perp,colors in [(False,1),(True,2)]:
  for r,sg in [(combo(clov(0,1,perp),clov(2,3,perp),1),1),(combo(clov(0,2,perp),clov(1,3,perp),-1),-1)]:
    for (i,x),a in r.items():
      for (j,y),b in r.items():
        delta=tuple(y[k]-x[k] for k in range(4))
        T[i,j,delta]+=sg*colors*(a[0]*b[2]+a[2]*b[0]+a[1]*b[1])
T={k:v for k,v in T.items() if v}
# Exact Laurent check in half-spacing variables exp(i p/2).
# q_i=-i(z_i-z_i^-1); q_i q_j=-(z_i-z_i^-1)(z_j-z_j^-1).
U=defaultdict(int)
for (i,j,r),v in T.items():
 for a,b in itertools.product((-1,1),repeat=2):
    z=list(r);z[i]+=a;z[j]+=b
    U[tuple(z)]-=a*b*v
U={z:v for z,v in U.items() if v}
# g coefficients multiplied by 2: (1+e^ip3) cos p2 -(1+e^ip0) cos p1
g={}
for a,b in [(3,2),(0,1)]:
 for r,s in itertools.product((0,2),(-2,2)):
    z=[0]*4;z[a]=r;z[b]=s;g[tuple(z)]=1 if a==3 else -1
V=defaultdict(int)
for r,a in g.items():
 for s,b in g.items(): V[tuple(x-y for x,y in zip(r,s))]+=32*a*b
assert U=={z:v for z,v in V.items() if v}
assert sum(v for (i,j,r),v in T.items() if i==j and not any(r))==192
print("PASS exact longitudinal Laurent identity and trace",len(U))


# Exact signed/permutation averaged numerator in u coordinates.  Work in
# integer polynomials: 24*N = sum over all axis permutations.
def pm(A,B):
 C=defaultdict(int)
 for a,v in A.items():
  for b,w in B.items(): C[tuple(x+y for x,y in zip(a,b))]+=v*w
 return dict(C)
def pa(*xs):
 C=defaultdict(int)
 for X,m in xs:
  for a,v in X.items(): C[a]+=m*v
 return {a:v for a,v in C.items() if v}
one={(0,0,0,0):1}
u=[{tuple(int(j==i) for j in range(4)):1} for i in range(4)]
c=[pa((one,1),(x,-1)) for x in u]
s=[one]+[{tuple(int(j in r) for j in range(4)):1 for r in itertools.combinations(range(4),k)} for k in range(1,5)]
n=pa((pm(pa((one,1),(c[0],1)),pm(c[1],c[1])),2),
     (pm(pa((one,1),(c[3],1)),pm(c[2],c[2])),2),
     (pm(pm(c[1],c[2]),pm(pa((one,1),(c[0],1)),pa((one,1),(c[3],1)))),-2))
per=[]
for p in itertools.permutations(range(4)): per.append(({tuple(a[p[j]] for j in range(4)):v for a,v in n.items()},1))
assert pa(*per)==pa((pm(s[1],s[1]),48),(pm(s[1],s[2]),-8),(s[1],24),(s[2],-168),(s[3],96),(s[4],-48))
print("PASS integer symmetrized numerator")

import numpy as np
# all nonnegative Taylor terms evaluated with outward IEEE binary64 bounds
def dn(a): return np.nextafter(a,-np.inf)
def up(a): return np.nextafter(a,np.inf)
def add(a,b): return (dn(a[0]+b[0]),up(a[1]+b[1]))
def sub(a,b): return (dn(a[0]-b[1]),up(a[1]-b[0]))
def mul(a,b): # general interval product
    v=np.broadcast_arrays(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return (dn(np.minimum.reduce(v)),up(np.maximum.reduce(v)))
def div0(a,b): return (dn(a[0]/b),up(a[1]/b)) # positive exact scalar
def pt(a): return (a,a)
T=32; M=16384
x=np.arange(T*M+1,dtype=float)/M
y=x/64
e=pt(np.ones_like(x)); term=e
for k in range(1,25):
    term=div0(mul(term,pt(y)),k)
    e=sub(e,term) if k%2 else add(e,term)
# next alternating term bounds exact exp(-y), after even truncation
term=div0(mul(term,pt(y)),25)
e=(dn(e[0]-term[1]),e[1])
for _ in range(6): e=mul(e,e)
z=pt((x/2)**2) # exact: dyadic numerator <= 2^19, square <=2^38
p=pt(np.ones_like(x)); q=pt(x/2)
a=p;b=q
for k in range(1,129):
    p=div0(mul(p,z),k*k);q=div0(mul(q,z),k*(k+1))
    a=add(a,p);b=add(b,q)
# ratios thereafter <=256/(129^2)<1/2, tail <= twice next
p=div0(mul(p,z),129**2);q=div0(mul(q,z),129*130)
a=(a[0],up(a[1]+up(2*p[1])));b=(b[0],up(b[1]+up(2*q[1])))
phi=mul(e,a); psi=mul(e,sub(a,b))
f=mul(mul(psi,psi),add(sub(mul(pt(21.),mul(phi,phi)),mul(pt(8.),mul(phi,psi))),mul(psi,psi)))
assert np.min(f[0])>0
# all positive, explicit summation bound (even sequential n-1 additions)
N=T*M
err=2*N*2**-52
lo=dn(dn(np.sum(f[0][1:])*(1-err))/M)-2
hi=up(up(np.sum(f[1][:-1])*(1+err))/M+7/T**3)-2
print("I_T certified",dn(lo),up(hi))
assert lo>1.169 and hi<1.172
