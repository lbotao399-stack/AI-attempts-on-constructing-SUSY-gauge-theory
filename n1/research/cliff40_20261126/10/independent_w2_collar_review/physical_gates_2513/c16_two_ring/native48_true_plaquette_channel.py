from itertools import product
from collections import Counter
from math import factorial,comb
from functools import cache
from fractions import Fraction as Q
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
import json
a=(4,6,5,3);b=(5,5,5,3);x=(4,5,5,3)
P={a,b};O=set(neighbors(a))|set(neighbors(b))
W=set(neighbors(a))&set(neighbors(b))
sig=lambda o,z:(lambda e:qsign(e[:4],e[4],0,1))(edge(o,z)[0])
assert len(O)==14 and x in W and sig(x,a)*sig(x,b)==-1
assert R[0][edge(x,a)[0]]==-1
assert all(sig(o,a)*sig(o,b)==1 for o in W-{x})
S={o:sorted((z,sig(o,z)) for z in set(neighbors(o))-P) for o in O}
target={o:0 for o in W}
for z in (a,b):
 for i,o in enumerate(sorted(set(neighbors(z))-W)):
  target[o]=(1 if i<3 else -1)*sig(o,z)
vv=sorted(set().union(*({z for z,s in w} for w in S.values())))
E={z:[(o,s) for o,tab in S.items() for zz,s in tab if z==zz] for z in vv}
vv.sort(key=lambda z:(-len(E[z]),z));t=target.copy();A={};left={o:len(z) for o,z in S.items()}
def find(i):
 if i==len(vv):return True
 z=vv[i];J=E[z]
 for o,s in J:left[o]-=1
 for v in (-1,1):
  for o,s in J:t[o]-=s*v
  if all(abs(t[o])<=left[o] and (t[o]-left[o])%2==0 for o,s in J) and find(i+1):
   A[z]=v;return True
  for o,s in J:t[o]+=s*v
 for o,s in J:left[o]+=1
 return False
assert find(0)
assert all(sum(s*A[z] for z,s in S[o])==target[o] for o in O)
N=22
def add(p,q):
 return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))]
def mul(p,q):
 r=[Q()]*(len(p)+len(q)-1)
 for i,v in enumerate(p):
  for j,w in enumerate(q):r[i+j]+=v*w
 return r
def pairmul(A,B):return mul(A[0],B[0]),add(mul(A[1],B[0]),mul(A[0],B[1]))
def series(s,order):
 def one(dk):
  res=[Q()]*(N+1-order)
  for n in range(order,N+1):
   h=Q((2*n if dk else 1)*factorial(n),4**n*factorial(n)*factorial(n+1)*factorial(n-order))
   for j in range(n+1-order):res[j]+=h*comb(n-order,j)*2**(n-order-j)*(2*s)**j
  return res
 return one(0),one(1)
plus=series(1,0); minus=series(-1,0)
U=([Q(1)],[Q()])
for _ in range(3):U=pairmul(U,pairmul(plus,minus))
# Derivatives of g=| -exp(sJ) q+r|² averaged over common rotations fixing e0.
ss=([Q(),Q(2)],[Q()]); s2=([Q(4,3),Q(),Q(-4,3)],[Q()])
t1=pairmul(series(-1,1),ss);t2=pairmul(series(-1,2),s2)
rot=(add(t1[0],t2[0]),add(t1[1],t2[1]))
mass=pairmul(minus,plus); hessian=pairmul(rot,plus)
@cache
def beta(p,j):
 if p%2:return Q()
 if p:return Q(p-1,p+2*j+2)*beta(p-2,j)
 if j:return Q(2*j+1,2*j+2)*beta(0,j-1)
 return Q(1)
@cache
def mom(a,n,h):
 return sum(v*beta(n+i,h) for i,v in enumerate(U[a]) if (n+i)%2==0)
def integrate(P,ak,bk):
 return sum(v*sum(Q(comb(l,2*h),2*h+1)*mom(ak,l-2*h,h)*mom(bk,l-2*h,h) for h in range(l//2+1)) for l,v in enumerate(P) if v)
def calc(M):
 raw=integrate(M[0],0,0)
 k=integrate(M[1],0,0)+2*integrate(M[0],1,0)
 return raw,k
a0,ak=calc(mass);c0,ck=calc(hessian)
# Every field square <=4, all six jets first omitted <=8*n^3/(n!(n+1)!).
# All raw terms incl marked ssk bounded by 16, truncated by 17.
# 14-factor product perturbation and k-product rule bounded by 1e21 times tail.
n=N+1
err=Q(8*n**3,factorial(n)*factorial(n+1))/(1-Q(1,(n+1)*(n+2))*Q(n+1,n)**3)
r=10**21*err
assert r<Q(1,10**14)
# Only one marked factor; even s parity via global orthogonal reflection.
from native48_rational_gram_api import box,times,div,neg,plus as ibadd
A0,Ak,C0,Ck=[box(v,r) for v in (a0,ak,c0,ck)]
hh=div(C0,A0); ff=div(ibadd(Ck,neg(times(hh,Ak))),A0)
delta=Q(96,10**6)
robust=ff[0]-delta*(5+4*(112+delta))-4*delta**2*(1+112+delta)
assert robust>Q(6,1000)
def enc(x):
 d=10**14;return [str(Q(d*x[0]//1,d)),str(Q(-(-d*x[1]//1),d))]
print(json.dumps(dict(support=[(z,A[z]) for z in sorted(A)],shared=sorted(W),fields=sorted(target.items()),marked_negative=[x,a],
 raw=[enc(x) for x in (A0,Ak,C0,Ck)],hessian=enc(hh),mixed_flow=enc(ff),raw_safe_radius=float(r),ext_ball_chord_radius='1/1000000',ext_ball_strict_flow_lower=str(Q(6,1000)),
 physical_fixed_exterior_channel_only=True),indent=2))
