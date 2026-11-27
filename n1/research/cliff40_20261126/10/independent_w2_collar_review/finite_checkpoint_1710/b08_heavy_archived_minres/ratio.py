from fractions import Fraction as F
import hashlib,json,sys
from pathlib import Path
import numpy as np
from gram import pt,add,sub,mul,div,neg
PIN="8f563eee12013fc8caef99aa8c1d50d660acc448a1fe7e8b47465e5fd7bc68b5"
PIV="70039f80f69d36d37507a2a89ba04fa1cefd22cb0e2a4b0c8dda474c466b974e"
CANON="8a01fa754e094d24bbb68160f16df3a5eb103d4298dcacfe190306fce749933e"
def load_pivot(b):
 p=json.loads(b); c={k:v for k,v in p.items() if k not in ('minres_iterations', 'minres_info', 'measured_candidate_seconds', 'verified_seconds')}
 assert hashlib.sha256(json.dumps(c,sort_keys=True,separators=(",",":"),allow_nan=False).encode()).hexdigest()==CANON
 return p
def cd(a,b):
 r,i=b; den=add(square(r),square(i))
 if den[0]<=0: raise ArithmeticError("pivot enclosure contains zero")
 x,y=a
 return div(add(mul(x,r),mul(y,i)),den),div(sub(mul(y,r),mul(x,i)),den)
def square(x):
 a,b=x; z=mul(x,x);return (max(0,z[0]) if a<=0<=b else max(0,min(mul(pt(a),pt(a))[0],mul(pt(b),pt(b))[0])),z[1])
def cm(a,b):
 x,y=a;r,i=b
 return sub(mul(x,r),mul(y,i)),add(mul(x,i),mul(y,r))
def cs(a,b):return sub(a[0],b[0]),sub(a[1],b[1])
def cn(a):return neg(a[0]),neg(a[1])
def cp(a,b=0.):return pt(a),pt(b)
def enclosure(x):
 f=float(x)
 return (np.nextafter(f,-np.inf) if F(f)>x else f,np.nextafter(f,np.inf) if F(f)<x else f)
def ad(q):
 w,x,y,z=q; v=[x,y,z]; M=((0,-z,y),(z,0,-x),(-y,x,0)); n=sum(t*t for t in q)
 assert n>0
 return [[2*(v[i]*v[j]+w*M[i][j]+(w*w if i==j else 0))/n-int(i==j) for j in range(3)] for i in range(3)]
def pf(M):
 V=cp(1); swaps=0; piv=[]
 for k in range(0,len(M),2):
  def clearance(z): return max(max(0.,x,-y) for x,y in z)
  j=max(range(k+1,len(M)),key=lambda j:clearance(M[k][j]))
  if clearance(M[k][j])<=0:raise ArithmeticError("no verifiably nonzero pivot")
  if k+1!=j:
   M[j],M[k+1]=M[k+1],M[j]
   for r in M:r[j],r[k+1]=r[k+1],r[j]
   V=cn(V);swaps+=1
  t=M[k][k+1];piv.append(float(clearance(t)));V=cm(V,t)
  for i in range(k+2,len(M)):
   for j in range(i+1,len(M)):
    M[i][j]=cs(M[i][j],cd(cs(cm(M[k][i],M[k+1][j]),cm(M[k][j],M[k+1][i])),t))
    M[j][i]=cn(M[i][j])
 return V,swaps,min(piv)
def det_box(A):
 # Independent determinant Gaussian elimination, not squaring a Pf output.
 ans=cp(1)
 for i in range(len(A)):
  def clr(z): return max(max(0.,a,-b) for a,b in z)
  j=max(range(i,len(A)),key=lambda r:clr(A[r][i]))
  if clr(A[j][i])<=0: raise ArithmeticError("determinant pivot not certified")
  if i!=j:A[i],A[j]=A[j],A[i];ans=cn(ans)
  t=A[i][i];ans=cm(ans,t)
  for k in range(i+1,len(A)):
   f=cd(A[k][i],t)
   for l in range(i+1,len(A)):
    A[k][l]=cs(A[k][l],cm(f,A[i][l]))
 return ans
def independent_det(M,Z):
 K=[r[12:] for r in M[12:]]
 B=[[cp(float(i==j)) for j in range(12)] for i in range(12)]
 for i in range(12):
  for j in range(12):
   for k in range(12):
    a=K[i][k]
    if a != cp(0):B[i][j]=cs(B[i][j],cn(cm(a,Z[k][j])))
 return det_box(B)
def run(p,raw,j):
 z=p["compressed_complex_centers"]; rad=p["compressed_component_radii"]
 Z=[[cp(0) for _ in range(12)] for _ in range(12)]
 for a in range(12):
  for b in range(a+1,12):
   c=tuple(add(pt(z[a][b][t]),(-rad[a][b],rad[a][b])) for t in range(2))
   d=tuple(neg(add(pt(z[b][a][t]),(-rad[b][a],rad[b][a]))) for t in range(2))
   f=tuple((max(a0,b0),min(a1,b1)) for (a0,a1),(b0,b1) in zip(c,d))
   assert all(x<=y for x,y in f)
   Z[a][b]=f;Z[b][a]=cn(f)
 q0=tuple(map(F,map(float,np.frombuffer(raw,dtype="<f8").reshape(1296,4,4)[0,2])))
 R0=ad(q0)
 qs={"identity":(F(1),F(0),F(0),F(0)),"same_exact_normalized_raw":q0,"rotate_x":(F(3,5),F(4,5),F(0),F(0)),"rotate_yz":(F(1,3),F(0),F(2,3),F(2,3))}
 out=[]
 for key,q in qs.items():
  if key!="same_exact_normalized_raw":assert sum(x*x for x in q)==1
  R=ad(q);M=[[cp(0) for _ in range(24)] for _ in range(24)]
  for a in range(12):
   M[a][:12]=Z[a][:];M[a][a+12]=cp(1);M[a+12][a]=cp(-1)
  for s in range(2):
   for a in range(3):
    for b in range(3):
     x=12+3*s+a;y=18+3*s+b
     M[x][y]=enclosure(-(R[a][b]-R0[a][b])),pt(0.)
     M[y][x]=cn(M[x][y])
  det=independent_det(M,Z)
  res,sw,minp=pf(M)
  lo,hi=res[0]; il,ih=res[1]
  if not (il<=0<=ih and (lo>0 or hi<0)):raise ArithmeticError("unresolved oriented ratio")
  if key=="same_exact_normalized_raw":assert lo<=1<=hi
  assert det[0][0]>0 and det[1][0]<=0<=det[1][1]
  sq=mul((lo,hi),(lo,hi)); assert max(det[0][0],sq[0])<=min(det[0][1],sq[1]),(key,det,sq)
  out.append(dict(point=key,det_direct_re=list(map(float,det[0])),det_direct_im=list(map(float,det[1])),re=[float(lo),float(hi)],im=[float(il),float(ih)],signed_ratio=1 if lo>0 else -1,pivot_min=minp,swaps=sw))
 try:det_box([[cp(0)]])
 except ArithmeticError: pass
 else: raise AssertionError("invalid determinant fixture accepted")
 print(json.dumps(dict(seed=810011,pivot_orientation=p["orientation_from_historical_attestation"],mass_exact=p["mass_exact"],points=out,independent_det_failure_control=True),sort_keys=True))
if __name__=="__main__":
 p=Path(sys.argv[1]).read_bytes();r=Path(sys.argv[2]).read_bytes()
 assert hashlib.sha256(r).hexdigest()==PIN
 run(load_pivot(p),r,None)
