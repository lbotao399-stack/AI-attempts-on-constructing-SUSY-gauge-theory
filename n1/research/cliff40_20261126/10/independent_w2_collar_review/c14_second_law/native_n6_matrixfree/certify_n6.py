import sys, hashlib
from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal, localcontext
import numpy as np
from scipy.linalg import qr
B=Path(sys.argv[1]); raw=np.load(B/'start-700050.npy',allow_pickle=False)
assert hashlib.sha256(np.ascontiguousarray(raw,dtype='<f8').tobytes()).hexdigest()=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
V=216; n=2592; k=F(2592,20735); b=1-6*k; S=2**60
U=raw[:V,1:]; assert U.shape==(V,3,4)
xfile=Path(__file__).with_name('n6_X.npy')
assert hashlib.sha256(xfile.read_bytes()).hexdigest()=='2df2f83dabce3d1adc7e4da9c7bffb71a500764b4a5f1b0b1f32596732f2c7bb'
X=np.load(xfile,allow_pickle=False)
assert X.shape==(n,48) and np.all(np.isfinite(X))
Ps=np.array(([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]))
C=np.array([[0,1],[-1,0]])@Ps; Cd=C.conj().transpose(0,2,1)
def sh(x,i):
 c=list(np.unravel_index(x,(6,)*3)); c[i]=(c[i]+1)%6
 return int(np.ravel_multi_index(c,(6,)*3))
def idx(h,t,x,c):return h*6*V+t*3*V+3*x+c
moves=((0,0,1),(108,1,2))
p=sorted({idx(h,t,x,c) for a,i,_ in moves for x in [a,sh(a,i)] for h in range(2) for t in range(2) for c in range(3)})
def rot(q):
 w,x,y,z=[F(float(a)) for a in q]; v=[x,y,z]; d=sum(a*a for a in (w,x,y,z))
 cross=[[0,-z,y],[z,0,-x],[-y,x,0]]
 return [[((2*w*w-d if i==j else 0)+2*v[i]*v[j]+2*w*cross[i][j])/d for j in range(3)] for i in range(3)]
def build(reps):
 rows=[{} for _ in range(n)]
 def add(a,c,v,j):
  z=rows[a].setdefault(c,[F(0),F(0)])
  z[0]+=v*int(j.real); z[1]+=v*int(j.imag)
 for i in range(n):add(i,i,F(1),1)
 for x,u in enumerate(U):
  for mu in range(3):
   y=sh(x,mu); R=rot(u[mu]); h=reps.get((x,mu))
   if h is not None:R=[[v if a==h-1 else -v for v in row] for a,row in enumerate(R)]
   for aa in range(3):
    for cc in range(3):
     f=k*R[aa][cc]
     for t in range(2):
      for hh in range(2):
       i,j=idx(hh,t,x,aa),idx(hh,t,y,cc); add(i,j,f,-1);add(j,i,f,-1)
      for s in range(2):
       for h0,h1,c in ((0,1,1j*Cd[mu,s,t]),(1,0,-1j*C[mu,s,t])):
        add(idx(h0,s,x,aa),idx(h1,t,y,cc),f,c)
        add(idx(h0,s,y,cc),idx(h1,t,x,aa),f,-c)
 return rows
def fixed(M):
 return np.vectorize(lambda x:round(F(float(x))*S),otypes=[object])(M.real),np.vectorize(lambda x:round(F(float(x))*S),otypes=[object])(M.imag)
def maxabs(M):return max(map(abs,M.flat),default=0)
def mul(A,B):
 a,b=A;c,d=B
 return a@c-b@d,a@d+b@c
def diff(A,B,mult=S):
 return maxabs(A[0]-B[0]*mult)+maxabs(A[1]-B[1]*mult)
rows=build({})
xr,xi=fixed(X); xm=maxabs(xr)+maxabs(xi)
rhs=np.zeros((n,48),dtype=np.int64)
for j,i in enumerate(p):rhs[(i-6*V)%n,j]=1 if i>=6*V else -1
top=F(0); dmax=max(map(len,rows)); assert dmax<100
for i,row in enumerate(rows):
 ix=list(row)
 rr=np.array([round(row[c][0]*S) for c in ix],object)
 ii=np.array([round(row[c][1]*S) for c in ix],object)
 a,c=mul((rr,ii),(xr[ix],xi[ix]))
 e=int(maxabs(a-rhs[i].astype(object)*S*S)+maxabs(c))
 # l1-complex fixed-point rounding errors <=1/S for each factor.
 eb=F(e,S*S)+F(len(ix)*(xm+1)+sum(map(abs,rr))+sum(map(abs,ii)),S*S)
 top=max(top,eb)
rho=353*top # sqrt(2592*48)<353
assert rho<F(1,10**11)
print('exact native residual Frobenius upper',float(rho),flush=True)
G=(xr[p],xi[p]); Im=fixed(np.eye(48))
def q_to_k_row(j):return ((j-6*V)%n,1 if j>=6*V else -1)
logrows=[]
for flags in ((0,1),(1,0),(1,1)):
 rr=build({(a,i):h for on,(a,i,h) in zip(flags,moves) if on})
 E=[np.zeros((48,48),dtype=object),np.zeros((48,48),dtype=object)]
 for i,j in enumerate(p):
  row,sign=q_to_k_row(j)
  # Q = R^-1 K; row j equals sign of R_{row,j}.
  for l,c in enumerate(p):
   for s in (0,1):E[s][i,l]=round(S*sign*(rr[row].get(c,[0,0])[s]-rows[row].get(c,[0,0])[s]))
 a,z=mul(G,E); a+=Im[0]*S
 H=np.array(a,dtype=float)/S**2+1j*np.array(z,dtype=float)/S**2
 h=fixed(H)
 er=48*(F(diff((a,z),h),S*S)+F(1,S)+F(48*(xm+1)+maxabs(E[0])*48+maxabs(E[1])*48,S*S))
 assert er<F(1,10**12)
 q,r=qr(H)
 qf,rf=fixed(q),fixed(r)
 def prod_err(A,B,T):
  # product error for exact binary64 matrices recovered via nearest fixed grids.
  supA=maxabs(A[0])+maxabs(A[1]);supB=maxabs(B[0])+maxabs(B[1])
  return 48*(F(diff(mul(A,B),T),S*S)+F(1,S)+F(48*(supA+supB+1),S*S))
 qrerr=prod_err(qf,rf,h)
 ortho=prod_err((qf[0].T,-qf[1].T),qf,Im)
 assert qrerr<F(1,10**12) and ortho<F(1,10**12)
 # ||E_exact|| <= 4 k per modified bond, exact quaternion after normalization.
 d=sum(flags)*4*k
 total=er+qrerr+rho*d/b
 eta=total*(b+d)/b
 assert eta<F(1,10**8)
 with localcontext() as ctx:
  ctx.prec=70
  lr=Decimal(0)
  for val in np.diag(r):
   v=F(float(val.real))**2+F(float(val.imag))**2
   lr+=(Decimal(v.numerator)/Decimal(v.denominator)).ln()/4
 # half logdet error from reconstruction plus half logabsdet(q).
 logerr=24*eta/(1-eta)+12*ortho/(1-ortho)+F(1,10**60)
 assert logerr<F(1,10**7)
 logrows.append((lr,logerr))
 print(flags,str(lr),float(logerr), flush=True)
with localcontext() as ctx:
 ctx.prec=70
 c=logrows[2][0]-logrows[1][0]-logrows[0][0]
 err=sum(e for _,e in logrows)+F(1,10**60)
 assert err<F(2,10**10)
 assert F('-0.000168729784')<F(c)-err<F(c)+err<F('-0.000168729383')<0
 print('Gaussian rectangle center',str(c),'exact rational error <=',float(sum(e for _,e in logrows)+F(1,10**60)))
