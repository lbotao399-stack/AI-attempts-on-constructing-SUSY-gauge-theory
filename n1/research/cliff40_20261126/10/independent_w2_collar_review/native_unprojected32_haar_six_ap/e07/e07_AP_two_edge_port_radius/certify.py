from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import itertools,sys,hashlib,json,time
import numpy as np
from scipy.linalg import lu_factor,lu_solve
from sympy.polys.domains import ZZ_I
from sympy.polys.matrices import DomainMatrix
base=Path(__file__).resolve().parent.parent
wp=base/'legacy/ward_sample.py'
assert hashlib.sha256(wp.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(wp.parent))
from ward_sample import BIVECTOR
tic=time.monotonic(); S=2**44;q=1296;n=2*q
coord=list(itertools.product(range(6),repeat=3));ix={a:i for i,a in enumerate(coord)}
fw=np.array([[ix[tuple((v+(k==a))%6 for k,v in enumerate(x))] for a in range(3)] for x in coord]);bw=np.argsort(fw,axis=0)
def qmul(x,y):
 a,b,c,d=x;w,e,f,g=y
 return (a*w-b*e-c*f-d*g,a*e+b*w+c*g-d*f,a*f+c*w+d*e-b*g,a*g+d*w+b*f-c*e)
def qinv(q):return q[0],-q[1],-q[2],-q[3]
def adj(q0):
 w,x,y,z=q0;v=[x,y,z];c=[[0,-z,y],[z,0,-x],[-y,x,0]]
 return [[(2*w*w-1)*(i==j)+2*v[i]*v[j]+2*w*c[i][j] for j in range(3)] for i in range(3)]
raw={}
for x,a in itertools.product(range(216),range(3)):
 v=[(19*x+5*(a+1)+7*j)%29-14 for j in range(3)];s=sum(t*t for t in v)
 raw[x,a]=tuple(F(t,1600+s) for t in [1600-s,*[80*b for b in v]])
assert all(sum(t*t for t in u)==1 for u in raw.values())
quad=[tuple(F(t,2) for t in x) for x in ((1,1,-1,1),(1,-1,1,-1))]
active={(0,0),(35,0)}
pinned_inds=[0,210,216]
idx=np.concatenate([np.arange(6*x,6*x+6) for x in [0,36,35,71]])
ports=np.r_[idx,idx+q]
def exact_src():
 b=[[F(0),F(0)] for _ in range(q)]
 for k,(a,d) in enumerate(((0,1),(0,2),(1,2))):
  st=[(a,1),(d,1),(a,-1),(d,-1)]
  B=BIVECTOR[k+3,0,:2].conj()
  assert set(B.tolist())<={0,1,-1,1j,-1j}
  for x in range(216):
   for j in range(4):
    u=(F(1),F(0),F(0),F(0));y=x;bad=False
    for axis,sgn in st[j:]+st[:j]:
     if sgn<0:y=bw[y,axis]
     bad |= (y,axis) in active
     if bad:break
     v=raw[y,axis];u=qmul(u,v if sgn>0 else qinv(v))
     if sgn>0:y=fw[y,axis]
    if bad:continue
    assert y==x
    for spin in range(2):
     for c in range(3):
      i=6*x+3*spin+c
      val=u[c+1]/2
      b[i][0]+=int(B[spin].real)*val
      b[i][1]+=int(B[spin].imag)*val
 return b+[[F(0),F(0)] for _ in range(q)]
bsrc=exact_src()
def exact_matrix(u):
 rows=[{} for _ in range(n)]
 def put(i,j,re=F(0),im=F(0)):
  assert j not in rows[i]
  if re or im:rows[i][j]=(re,im)
 for i in range(q):put(i,i,F(4));put(q+i,q+i,F(-4))
 pspin=[[[1,0],[0,-1]],[[-1,0],[0,-1]],[[0,-1],[-1,0]]]
 for x,a in itertools.product(range(216),range(3)):
  y=fw[x,a];r=adj(u[x,a])
  for i,j,c,d in itertools.product(range(2),range(2),range(3),range(3)):
   X=6*x+3*i+c;Y=6*y+3*j+d
   w=r[c][d]/2
   if i==j:
    put(X,Y,-w);put(Y,X,-w);put(q+X,q+Y,w);put(q+Y,q+X,w)
   b=pspin[a][i][j]*w
   re,im=(b,F(0)) if a==1 else (F(0),b)
   # P[X,Y], P[Y,X]= -P[X,Y], and Hermitian upper right.
   put(q+X,Y,re,im);put(q+Y,X,-re,-im)
   put(Y,q+X,re,-im);put(X,q+Y,-re,im)
 return rows
def upnorm(x):
 # dyadic ceiling of sqrt of nonnegative rational, 44 bits.
 return F(isqrt((x*S*S).numerator//(x*S*S).denominator)+1,S)
def dyad(x):return int(round(x*S))
def solve_cert(rows, subset):
 HR=np.zeros((n,n),dtype=np.int64);HI=HR.copy(); er=[F(0)]*n;ec=er.copy()
 for i,row in enumerate(rows):
  for j,(re,im) in row.items():
   ar,ai=dyad(re),dyad(im)
   HR[i,j]=ar;HI[i,j]=ai
   err=(abs(re-F(ar,S))+abs(im-F(ai,S)))
   er[i]+=err;ec[j]+=err
 eta=max(max(er),max(ec))
 assert eta<F(1,10**11)
 k=1+len(subset)
 rhsR=np.zeros((n,k),np.int64);rhsI=rhsR.copy();be=F(0)
 for i,(r,v) in enumerate(bsrc):
  ar,ai=dyad(r),dyad(v);rhsR[i,0]=ar;rhsI[i,0]=ai
  be+=(r-F(ar,S))**2+(v-F(ai,S))**2
 for c,j in enumerate(subset,1):rhsR[j,c]=S
 H=HR/S+1j*HI/S;rhs=rhsR/S+1j*rhsI/S
 X=lu_solve(lu_factor(H,check_finite=False),rhs,check_finite=False)
 assert np.all(np.isfinite(X)) and np.max(abs(X))<30
 XR=np.rint(X.real*S).astype(np.int64).astype(object);XI=np.rint(X.imag*S).astype(np.int64).astype(object)
 res=0;norm=0
 for i,row in enumerate(rows):
  ix=np.fromiter(row,dtype=int)
  a=HR[i,ix].astype(object);b=HI[i,ix].astype(object)
  rr=a@XR[ix]-b@XI[ix]-rhsR[i].astype(object)*S
  ri=a@XI[ix]+b@XR[ix]-rhsI[i].astype(object)*S
  res+=sum(rr*rr+ri*ri)
  norm+=sum(XR[i]*XR[i]+XI[i]*XI[i])
 e=upnorm(F(res,S**4))+eta*upnorm(F(norm,S*S))+upnorm(be)
 assert e<F(1,10**8)
 return XR,XI,e,eta
def exact_delta(base,now):
 ar=np.zeros((48,48),dtype=object);ai=ar.copy();rr=[F(0)]*48;cc=rr.copy();pn=rr.copy();qnorm=rr.copy()
 for i,r in enumerate(ports):
  for j,c in enumerate(ports):
   a,b=now[r].get(c,(0,0));u,v=base[r].get(c,(0,0));a,b=F(a-u),F(b-v)
   ar[i,j]=dyad(a);ai[i,j]=dyad(b)
   err=abs(a-F(ar[i,j],S))+abs(b-F(ai[i,j],S));rr[i]+=err;cc[j]+=err
   a=abs(a)+abs(b);pn[i]+=a;qnorm[j]+=a
 return ar,ai,max(max(rr),max(cc)),max(max(pn),max(qnorm))
def det_scale(A,B,G,J,ee,dd,dmax):
 r=A@G-B@J; z=A@J+B@G
 for i in range(48):r[i,i]+=S*S
 ints=[[ZZ_I(int(r[i,j]),int(z[i,j])) for j in range(48)] for i in range(48)]
 d=DomainMatrix(ints,(48,48),ZZ_I).det()
 # true (I+Delta G)^-1 <= 1+||Delta||; and G true <= 1.
 eps=(1+dmax)*(dd+(dmax+dd)*ee)
 # det(mid)/det(true) differs from 1 by at most (1+eps)^48-1.
 o=(1+eps)**48-1
 assert o<F(1,1000)
 mid=F(int(d.x),S**96);assert mid>0
 lo=-upnorm(mid/(1+o)) + F(1,S) # flip upward rounding to floor lower below
 lo=-lo
 hi=upnorm(mid/(1-o))
 # upnorm is floor+one; lo=floor.
 assert 0<lo<hi
 return lo,hi,eps
def complex_mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def l1(z):return abs(z[0])+abs(z[1])
center=exact_matrix(raw)
G0,J0,eg,_=solve_cert(center,ports)
G0=G0[ports,1:];J0=J0[ports,1:]
rect=[];receipt=[]
for a,b in [(0,0),(1,0),(0,1),(1,1)]:
 u=dict(raw)
 if a:u[0,0]=quad[0]
 if b:u[35,0]=quad[1]
 mat=exact_matrix(u)
 X,Y,e,_=solve_cert(mat,[q+j for j in pinned_inds])
 vals=[]
 for i,j in ((0,1),(0,2),(1,2)):
  x=pinned_inds[i]; z=pinned_inds[3-i-j]
  Q=(F(X[x,j+1],S),F(Y[x,j+1],S)); Z=(F(X[z,0],S),F(Y[z,0],S))
  vals.append((complex_mul(Q,Z)[0],e*(l1(Q)+l1(Z)+e)))
 # ordered wedge coefficient Q_01 z_2 - Q_02 z_1 +Q_12 z_0
 v=vals[0][0]-vals[1][0]+vals[2][0];dv=sum(k[1] for k in vals)
 if a or b:
  A,B,dd,dmax=exact_delta(center,mat)
  lo,hi,eps=det_scale(A,B,G0,J0,eg,dd,dmax)
 else:lo=hi=F(1);eps=F(0)
 rng=[j*k for j in (v-dv,v+dv) for k in (lo,hi)]
 rect.append((min(rng),max(rng)))
 receipt.append({'full_solve_exact_residual_bound':float(e),'radius_rel_small_matrix':float(eps),'normalized_determinant_sqrt':list(map(float,(lo,hi))),'signed_scalar_before_sqrt486':list(map(float,rect[-1]))})
lo=rect[0][0]-rect[1][1]-rect[2][1]+rect[3][0]
hi=rect[0][1]-rect[1][0]-rect[2][0]+rect[3][1]
assert lo/23>F(2,10**5) and hi/22<F(3,10**5)
print(json.dumps({'strict_Real_rectangle_contrast_in_F00ref_units':[float(lo/23),float(hi/22)],'directed_decimal_certificate':[2e-5,3e-5],'receipt':receipt,'reference_exact_port_error':float(eg),'seconds':time.monotonic()-tic}))

