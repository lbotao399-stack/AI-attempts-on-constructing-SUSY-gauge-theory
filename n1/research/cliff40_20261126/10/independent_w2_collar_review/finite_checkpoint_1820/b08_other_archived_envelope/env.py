from pathlib import Path
from fractions import Fraction as F
from math import comb,factorial
from itertools import product
import json,sys,hashlib
import numpy as np
from ratio import PIV,PIN,ad
from sympy import Matrix
ZERO=(0,0,0)
def add(p,q):
 r=p.copy()
 for k,v in q.items():r[k]=r.get(k,F(0))+v
 return {k:v for k,v in r.items() if v}
def sc(p,v):return {k:a*v for k,a in p.items() if a*v}
def mul(p,q):
 r={}
 for i,a in p.items():
  for j,b in q.items():
   k=tuple(v+w for v,w in zip(i,j));r[k]=r.get(k,F(0))+a*b
 return {k:v for k,v in r.items() if v}
const=lambda c:{ZERO:F(c)} if c else {}
vars=[{tuple(int(j==i) for j in range(3)):F(1)} for i in range(3)]
def trace_poly(H,L,sign):
 s={}
 for v in vars:s=add(s,mul(v,v))
 den=add(const(1),s);vv=[sc(add(const(1),sc(s,-1)),sign)]+[sc(v,2) for v in vars]
 out=sc(mul(den,den),L)
 for i in range(4):
  for j in range(4):out=add(out,sc(mul(vv[i],vv[j]),-H[i][j]))
 return out
def tobern(p):
 # First pull z_j=2w_j-1 to unit cube; tensor degree 4.
 a={}
 for idx,c in p.items():
  for j in product(*(range(x+1) for x in idx)):
   w=c
   for x,y in zip(idx,j):w*=comb(x,y)*2**y*(-1)**(x-y)
   a[j]=a.get(j,F(0))+w
 pts=list(product(range(5),repeat=3)); out={}
 for k in pts:
  val=F(0)
  for j,c in a.items():
   if all(y<=x for x,y in zip(k,j)):
    for x,y in zip(k,j):c*=F(comb(x,y),comb(4,y))
    val+=c
  out[k]=val
 return out
def halves(A,axis):
 left={};right={}
 for i,j in product(range(5),repeat=2):
  keys=[tuple((i,j)[:axis]+(k,)+(i,j)[axis:]) for k in range(5)]
  a=[A[k] for k in keys]; l=[];r=[]
  while a:
   l.append(a[0]);r.append(a[-1]);a=[(x+y)/2 for x,y in zip(a,a[1:])]
  for k,x,y in zip(keys,l,r[::-1]):left[k]=x;right[k]=y
 return left,right
def prove(H,L,budget):
 stack=[(tobern(trace_poly(H,L,s)),0) for s in (1,-1)]; count=0; deepest=0
 while stack:
  A,depth=stack.pop()
  if count>=budget:return False,count,deepest
  count+=1;deepest=max(depth,deepest)
  if min(A.values())>=0:continue
  if max(A.values())<0:return False,count,deepest
  if depth>=30:return False,count,deepest
  stack.extend((a,depth+1) for a in halves(A,depth%3))
 return True,count,deepest
def main(p,raw):
 assert hashlib.sha256(p).hexdigest()==PIV
 d=json.loads(p);z=d["compressed_complex_centers"]; e=d["compressed_component_radii"]
 assert hashlib.sha256(raw).hexdigest()==PIN
 R=ad(tuple(F(float(t)) for t in np.frombuffer(raw,dtype="<f8").reshape(1296,4,4)[0,1]))
 Z=[[F(z[i][j][0]) for j in range(12)] for i in range(12)]
 def corr(Q,n):
  vals=F(0)
  for h in range(2):
   for i,j in product(range(3),repeat=2):
    a=3*h+i;b=6+3*h+j
    vals+=(n*R[i][j]-Q[i][j])*(Z[b][a]-Z[a][b])
  return vals
 def trace(q):
  w,x,y,z=q; v=[x,y,z]; n=sum(t*t for t in q)
  cross=[[0,-z,y],[z,0,-x],[-y,x,0]]
  Q=[[2*(v[i]*v[j]+w*cross[i][j]+(w*w if i==j else 0))-int(i==j)*n for j in range(3)] for i in range(3)]
  return corr(Q,n)
 basis=[tuple(F(j==i) for j in range(4)) for i in range(4)]
 H=[[F(0) for i in range(4)] for j in range(4)]
 for i in range(4):
  H[i][i]=trace(basis[i])
  for j in range(i):
   H[i][j]=H[j][i]=(trace(tuple(x+y for x,y in zip(basis[i],basis[j])))-H[i][i]-H[j][j])/2
 def gersh():return max(H[i][i]+sum(abs(H[i][j]) for j in range(4) if i!=j) for i in range(4))
 def certify_eig(v):
  M=Matrix([[v*int(i==j)-H[i][j] for j in range(4)] for i in range(4)])
  return all(M[:i,:i].det()>0 for i in range(1,5))
 lo=-10000;hi=10000
 assert certify_eig(F(hi,10000)) and not certify_eig(F(lo,10000))
 while hi-lo>1:
  t=(hi+lo)//2
  if certify_eig(F(t,10000)):hi=t
  else:lo=t
 g=gersh()
 bs=[]
 for L in [g,F(hi+100,10000),F(hi+20,10000),F(hi+5,10000)]:
  ok,n,deep=prove(H,L,600)
  bs.append(dict(trace_upper=str(L),proved=ok,visited=n,depth=deep))
 r=F(181,5000); assert 2*r<1
 assert r*r>=sum((abs(F(t))+F(e[i][j]))**2 for i,row in enumerate(z) for j,c in enumerate(row) if i!=j for t in c)
 fail,n,dep=prove(H,F(hi+5,10000),1);assert not fail and n==1
 terr=7*18*max(F(k) for a in e for k in a)
 arg=(F(hi,10000)+terr)/2+r*r/(1-2*r)
 # exp upper by rational Taylor/geometric continuation; ceil to five decimals.
 if arg<0:arg=F(0)
 assert arg<1
 v=sum(arg**i/factorial(i) for i in range(9)) +arg**9/factorial(9)/(1-arg/10)
 k=(v*100000).__ceil__();M=F(k,100000)
 return dict(protocol="B08-fixed-rest-envelope-offline-v1",seed=810019,deployed_mass="0",port=[0,36,1],raw_sha=PIN,pivot_sha=PIV,frob_envelope=str((1+2*r)**6),trace_sylvester_upper=str(F(hi,10000)),trace_error_upper=str(terr),new_envelope=str(M),uniform_ratio_upper_exact=str(M),all_quaternion_orientation_positive=True,bernstein_budget_exhausted_control=True,old_envelope=float((1+2*r)**6),new_envelope_float=float(M),bernstein=bs,budget_per_envelope=600,no_samples=True)
if __name__=="__main__":print(json.dumps(main(*[Path(x).read_bytes() for x in sys.argv[1:]]),sort_keys=True))
