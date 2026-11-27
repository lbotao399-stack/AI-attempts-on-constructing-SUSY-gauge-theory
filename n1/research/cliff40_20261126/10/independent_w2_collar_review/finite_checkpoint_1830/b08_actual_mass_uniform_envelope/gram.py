"""Directed local plaquette Gram floors on the actual pinned archived f64 fields; no solve."""
import argparse,hashlib,json
from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
import numpy as np
PINS={810019:"b8c339e42c0087d88a859932f07a51ea9bd1dbbe42e4a2cae953893109d77733",
810011:"8f563eee12013fc8caef99aa8c1d50d660acc448a1fe7e8b47465e5fd7bc68b5"}
up=lambda x:np.nextafter(x,np.inf)
dn=lambda x:np.nextafter(x,-np.inf)
def pt(x):return x,x
def add(x,y):return dn(x[0]+y[0]),up(x[1]+y[1])
def neg(y):return -y[1],-y[0]
def sub(x,y):return add(x,neg(y))
def mid(x):return (x[0]+x[1])*.5
def mul(x,y):
 q=[a*b for a in x for b in y]
 return dn(np.minimum.reduce(q)), up(np.maximum.reduce(q))
def div(x,y):
 assert np.all(y[0]>0)
 q=[a/b for a in x for b in y]
 return dn(np.minimum.reduce(q)), up(np.maximum.reduce(q))
def su(l):
 x=pt(0.)
 for y in l:x=add(x,y)
 return x
def qu(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return (sub(sub(sub(mul(w,W),mul(x,X)),mul(y,Y)),mul(z,Z)),
         sub(add(add(mul(w,X),mul(x,W)),mul(y,Z)),mul(z,Y)),
         sub(add(add(mul(w,Y),mul(y,W)),mul(z,X)),mul(x,Z)),
         sub(add(add(mul(w,Z),mul(z,W)),mul(x,Y)),mul(y,X)))
def shift_geom(n):
 site=np.arange(n**4).reshape((n,)*4)
 return [[np.roll(site,q,axis=k).ravel() for k in range(4)] for q in (-1,1)]
def edge_audit(axes):
 w=shift_geom(6); ids=np.arange(6**4)
 counts=np.zeros((6**4,4),dtype=int)
 for a,b in combinations(axes,2):
  base=[(a,1),(b,1),(a,-1),(b,-1)]
  for j in range(4):
   x=ids;seam=np.zeros(len(x),dtype=int)
   for d,sg in base[j:]+base[:j]:
    if sg<0:x=w[1][d][x]
    if d==0:seam+=(x//(6**3)==5)
    np.add.at(counts[:,d],x,1)
    if sg>0:x=w[0][d][x]
   assert np.array_equal(x,ids) and not np.any(seam%2)
 for k in range(4):
  assert np.all(counts[:,k]==(8*(len(axes)-1) if k in axes else 0))
 return int(counts.max())

def grams(u,axes):
 w=shift_geom(6);ids=np.arange(len(u));out=[[pt(np.zeros(len(u))) for _ in range(3)] for _ in range(3)]
 for a,b in combinations(axes,2):
  base=[(a,1),(b,1),(a,-1),(b,-1)]
  for j in range(4):
   x=ids;h=(pt(1.),pt(0.),pt(0.),pt(0.))
   for d,s in base[j:]+base[:j]:
    if s<0:x=w[1][d][x]
    q=[pt(u[x,d,k]) for k in range(4)]
    if s<0:q=[q[0],*[neg(z) for z in q[1:]]]
    h=qu(h,q)
    if s>0:x=w[0][d][x]
   assert np.array_equal(x,ids)
   norm=su(mul(v,v) for v in h);v=h[1:]
   for i in range(3):
    for j in range(i,3):
     q=su(mul(v[k],v[k]) for k in range(3) if k!=i) if i==j else neg(mul(v[i],v[j]))
     out[i][j]=add(out[i][j],div(mul(pt(4.),q),norm));out[j][i]=out[i][j]
 return out
def positive(matrix,t):
 # All tested t are dyadic with exact conversion to binary64.
 assert F(float(t))==t
 A,B,C=[sub(matrix[i][i],pt(float(t))) for i in range(3)]
 U,V,W=matrix[0][1],matrix[0][2],matrix[1][2]
 L=sub(mul(A,B),mul(U,U))
 det=su([mul(mul(A,B),C),mul(pt(2.),mul(mul(U,V),W)),
         neg(mul(A,mul(W,W))),neg(mul(B,mul(V,V))),neg(mul(C,mul(U,U)))])
 minima=[float(np.min(x[0])) for x in (A,L,det)]
 return all(x>0 for x in minima),minima
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('root',type=Path);a=p.parse_args()
 out=[]
 for seed,pin in PINS.items():
  b=(a.root/f"{seed}.f64").read_bytes();assert hashlib.sha256(b).hexdigest()==pin
  u=np.frombuffer(b,dtype='<f8').reshape(1296,4,4);assert np.isfinite(u).all()
  for axes in ((1,2,3),(0,1,2,3)):
   M=grams(u,axes)
   # Choose via value-agnostic dyadic grid, not trusting the descriptive eigenvalue.
   lo,hi=0,16*1024
   assert positive(M,F(0))[0]
   while hi-lo>1:
    i=(lo+hi)//2
    if positive(M,F(i,1024))[0]:lo=i
    else:hi=i
   bound=F(lo,1024);ok,d=positive(M,bound);assert ok
   repetitions=edge_audit(axes)
   W=bound/(8*repetitions)
   right={810019:F(-21,1000),810011:F(-19,1000)}[seed] if len(axes)==4 else -W/2
   assert right+W>0
   out.append(dict(seed=seed,axes=list(axes),field_sha256=pin,gram_floor=str(bound),
     sylvester_lower_minima=d,W_floor=str(W),strict_positive_ray_endpoint=str(right),link_repetitions=repetitions,clears_original_window=W>F(1,2592)))
 print(json.dumps(out,indent=2))
if __name__=='__main__':main()

