import json,sys
from fractions import Fraction as F
from pathlib import Path
a,b=[json.loads(Path(p).read_text().split('DATA ')[-1].splitlines()[0]) for p in ('f.out','r.out')]
A,B=[[tuple(map(F,j)) for j in d['boxes']] for d in (a,b)]
ac,bc=[list(map(F,d['cores'])) for d in (a,b)]
assert ac[2]==-bc[2] and ac[3]==-bc[3] and ac[5]==bc[5]==0
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def minus(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 q=[u*v for u in a for v in b];return min(q),max(q)
def mix(w):
 return [plus(mul(x,(w,w)),mul(y,(1-w,1-w))) for x,y in zip(A,B)]
def display(w):
 c1,c2,t1,t2,r1,r2=mix(w)
 p=minus(mul(t1,r2),mul(t2,r1))
 d=minus(mul(c1,t2),mul(c2,t1))
 print(w, 'P',tuple(map(float,p)), 'D',tuple(map(float,d)), 'tau',tuple(map(float,t1)),tuple(map(float,t2)))
 return p,d
p,d=display(F(1,2))
assert max(map(abs,p))<F(31,10**12)
assert max(map(abs,d))<F(21,10**11)
for w in (F(499,1000),F(501,1000)):
 p,d=display(w)
 assert (d[1]<0) if w<F(1,2) else (d[0]>0)
coef=[json.loads(Path(p).read_text().split('COEF ')[-1].splitlines()[0]) for p in ('f.out','r.out')]
def cfold(rows):
 from collections import defaultdict
 out=defaultdict(F)
 for (t,xyz,i),v in rows:
  if i>1:
   order=sorted(range(3),key=lambda j:abs(xyz[j]))
   sign=1 if xyz[i-2]>=0 else -1
   key=(t,tuple(sorted(map(abs,xyz))),2+order.index(i-2))
  else:
   sign=1
   key=(t,tuple(sorted(map(abs,xyz))),i)
  out[key]+=F(v)*sign
 return {k:v for k,v in out.items() if v}
for i in (0,1): assert cfold(coef[0][i])=={k:-v for k,v in cfold(coef[1][i]).items()}
assert not cfold(coef[0][2]) and not cfold(coef[1][2])
print('all-m exact symbolic neutral coefficient cancellation verified')
gg=(F(a['dG'])+F(b['dG']))/2
c1,c2,_,_,r1,_=mix(F(1,2))
# Literal τ/R port L1 caps from shared bound.py, weighted t11/13.
tt=(-10*gg,10*gg)
rr=(-20*gg,20*gg)
p=minus(mul(tt,rr),mul(tt,r1)); d=minus(mul(c1,tt),mul(c2,tt))
assert max(map(abs,p))<F(24,10**13)
assert max(map(abs,d))<F(17,10**12)
print('cancellation-first physical equal-weight union:', 'P',tuple(map(float,p)), 'D',tuple(map(float,d)), 'tau',tuple(map(float,tt)))
# Recenter mean τ at exact (2w−1) τ_base and propagate only scaled native base uncertainty plus remote mismatch.
for w in (F(4999,10000),F(5001,10000)):
 c1,c2,_,_,r1,_=mix(w)
 dg=w*F(a['dG'])+(1-w)*F(b['dG'])
 def tb(i):
  rr=A[i][1]-ac[i]-10*F(a['dG'])
  assert rr>=0
  g=ac[i]*(2*w-1); r=abs(2*w-1)*rr+10*dg
  return g-r,g+r
 t1,t2=(tb(i) for i in (2,3))
 dd=minus(mul(c1,t2),mul(c2,t1))
 assert (dd[1]<0) if w<F(1,2) else(dd[0]>0)
 print('diagnostic D mixing root bracket',w,tuple(map(float,dd)))
di=[json.loads(Path(p).read_text().split('DER ')[-1]) for p in ('f.out','r.out')]
ome=sum(F(v['omega']) for v in di)/2
def symmetric(r):return -r,r
t=symmetric(10*gg)
tr=symmetric(10*ome)
r2=symmetric(20*gg)
r2pr=symmetric(20*ome)
def meanprime(i):
 u,v=[tuple(map(F,d['prim'][i])) for d in di]
 return F(u[0]+v[0],2)-F(u[1]+v[1],2),F(u[0]+v[0],2)+F(u[1]+v[1],2)
c1p,c2p,r1p=(meanprime(i) for i in (0,1,4))
Dp=minus(plus(mul(c1p,t),mul(c1,tr)),plus(mul(c2p,t),mul(c2,tr)))
Pp=minus(plus(mul(tr,r2),mul(t,r2pr)),plus(mul(tr,r1),mul(t,r1p)))
assert max(map(abs,Pp))<F(1,10**9) and max(map(abs,Dp))<F(1,10**8)
print('certified relative score, G sensitivity',[(float(F(d['score'])),float(F(d['delta1'])),float(F(d['omega']))) for d in di])
print('mean C1prime C2prime R1prime',*[tuple(map(float,v)) for v in (c1p,c2p,r1p)])
print('m=0 paired derivative bounds',*[tuple(map(float,v)) for v in (tr,Pp,Dp)])
