import runpy,contextlib,io,sys,json
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import numpy as np
from scipy.linalg import lu_factor,lu_solve
from hashlib import sha256
f=Path('middle-directed.py')
assert sha256(f.read_bytes()).hexdigest()==Path('middle-directed.pinned.sha256').read_text().strip()
argv=sys.argv[:];sys.argv=[str(f)]+argv[1:]
with contextlib.redirect_stdout(io.StringIO()): raw=runpy.run_path(str(f),run_name='__main__')
c=raw['c']; batch=c['batch']; rr=raw['RR']+raw['T1']; ll=raw['LL']+raw['T0']
B0=raw['B0'];B3=raw['B3'];I=c['I'];C=c['C'];iv=c['iv']; exact=c['exact']
def ivf(x):
 x=F(x);return I(x.numerator)/x.denominator
def ab0(x):return abs(x.real)+abs(x.imag)
S=1+2.**-33
def inflate(x):return S*x+1e-285
def one(z):
 z=z if hasattr(z,'_mpci_') else C(z);p=[]
 for a in [z.real,z.imag]:
  l,h=exact(a.a),exact(a.b)
  q=float((l+h)/2);e=float(max(F(q)-l,h-F(q)))
  p.append((q,e))
 return complex(p[0][0],p[1][0]),float(inflate(p[0][1]+p[1][1]))
def pack(Z):
 vals=[one(z) for z in np.asarray(Z,dtype=object).flat];shape=np.asarray(Z,dtype=object).shape
 return np.array([x[0] for x in vals]).reshape(shape),np.array([x[1] for x in vals]).reshape(shape)
def B(z):
 z=np.asarray(z);return z,np.zeros(z.shape)
def sum_pos(a):return inflate(np.sum(a))
def M(x,y):
 a,u=x;b,v=y
 def mm(a,b):return np.einsum('...ij,...jk->...ik',a,b,optimize=False)
 t=mm(a,b)
 g=2.**-44 if a.shape[-1]>8 else 2.**-48
 err=inflate(mm(ab0(a),v)+mm(u,ab0(b))+mm(u,v)+g*mm(ab0(a),ab0(b)))
 return t,err
def A(x,y,sign=1):
 a,u=x;b,v=y
 return a+sign*b,inflate(u+v+2.**-50*(ab0(a)+ab0(b)))
def normrows(x):
 a,u=x
 return float(inflate(np.max(np.sum(ab0(a)+u,axis=-1))))
def scalecomb(p, coef):
 cen,err=p
 t=np.einsum('a,aij->ij',coef[0],cen,optimize=False)
 absvec=ab0(coef[0])
 e=np.einsum('a,aij->ij',absvec,err,optimize=False)+np.einsum('a,aij->ij',coef[1],ab0(cen)+err,optimize=False)
 e+=2.**-48*np.einsum('a,aij->ij',absvec,ab0(cen),optimize=False)
 return t,inflate(e)
K=pack(batch(rr,ll))
R=pack([batch(rr,q) for q in B0])
P=pack([batch(q,ll) for q in B3])
F0=pack([[batch(p,q) for q in B0] for p in B3])
sg=np.array([1,1,-1,-1])
E48=np.eye(48)
def adj(q):
 w,x,y,z=q
 return [[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],
 [2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],
 [2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]
def delta(q):
 t=adj(q)
 return pack([[int(i==j)-t[i][j] for j in range(3)] for i in range(3)])
def DB(a):
 T=np.zeros((48,48),complex);U=np.zeros((48,48))
 for j,(h,e) in enumerate(a):
  for k in range(4):
   s=slice(12*j+3*k,12*j+3*k+3)
   T[s,s]=h if k<2 else h.T
   U[s,s]=e if k<2 else e.T
 return T,U
def trace_mark(q,r,src,sink,X,eX):
 BB=scalecomb(F0,src) if False else None
 vv,ee=F0
 ff=[];fe=[]
 for h in range(3):
  z=scalecomb((vv[h],ee[h]),src);ff.append(z[0]);fe.append(z[1])
 direct=scalecomb((np.array(ff),np.array(fe)),sink)
 prod=M(scalecomb(P,sink),(X,np.full(X.shape,eX)))
 G=A(direct,prod,-1);value=-float(np.sum(sg*G[0].diagonal().real))/216
 er=float(inflate((np.sum(G[1].diagonal())+2.**-48*np.sum(ab0(G[0].diagonal())))/216))
 return value,er
def cert(q,s,r,w,d_q,d_s,d_r,d_w):
 d=DB([d_q,d_s,d_r,d_w]); MM=A(B(E48),M(d,K))
 src=pack(q[1:]);sink=pack(r[1:])
 RHS=M(d,scalecomb(R,src))
 fac,pv=lu_factor(MM[0],check_finite=False)
 sol=lu_solve((fac,pv),RHS[0],check_finite=False)
 inv=lu_solve((fac,pv),E48,check_finite=False)
 nx=normrows(A(B(E48),M(B(inv),MM),-1))
 assert nx<.05
 inv_cap=inflate(normrows(B(inv))/(1-nx))
 eX=inflate(inv_cap*normrows(A(RHS,M(MM,B(sol)),-1)))
 L=np.tril(fac,-1)+E48;U=np.triu(fac)
 perm=np.arange(48)
 for j,p in enumerate(pv):perm[[j,p]]=perm[[p,j]]
 Pm=(MM[0][perm],MM[1][perm])
 rw=normrows(A(Pm,M(B(L),B(U)),-1))
 qdet=inflate(inv_cap*rw/(1-inv_cap*rw))
 assert qdet<2.**-18
 d0=np.prod(U.diagonal())*(-1)**np.count_nonzero(pv!=np.arange(48))
 assert d0.real>0 and abs(d0.imag)<abs(d0.real)*2.**-35
 # sqrt(|(prod Uii) det(P)|), magnitude interval: complex product rounding,
 # plus | |z|-Re z | <= (Im z)^2/Re z for positive real part.
 pf=np.sqrt(d0.real)
 rpf=inflate(pf*(24*qdet/(1-24*qdet)+2.**-43))
 m,er=trace_mark(q,r,src,sink,sol,eX)
 z=pf*m;e=inflate(abs(pf)*er+rpf*(abs(m)+er)+2.**-50*abs(z))
 assert np.isfinite(e)
 return z,float(e),float(qdet),float(eX)
def sample_qs(xx):
 x,a,y,b,d=map(lambda k:ivf(F(k,16)),xx)
 Q=iv.sqrt(1-x*x-a*a);Z=iv.sqrt((1-x*x-a*a)*(1-y*y-b*b)-d*d)
 return [x,a,Q,I(0)],[[y,b,i*Z/Q,d/Q] for i in [1,-1]]
phi=(1+iv.sqrt(I(5)))/2
dirs=[[a[(k-j)%3]/iv.sqrt(1+phi*phi) for k in range(3)] for j in range(3) for z in [-1,1] for t in [-1,1] for a in [[0,z,t*phi]]]
from check import haar
nodes=[F(k,5) for k in [-4,-3,-1,1,3,4]]
def weight(n):
 p=[F(1)]
 for j,w in enumerate(nodes):
  if j==n:continue
  u=[F(0)]*(len(p)+1)
  for i,k in enumerate(p):u[i]-=w*k/(nodes[n]-w);u[i+1]+=k/(nodes[n]-w)
  p=u
 def pm(k):
  h=sum(F(32**j,factorial(j))*haar(k+j) for j in range(185))
  tail=F(32**185,factorial(185))/(1-F(32,186))
  return ivf(h)+I([0,ivf(tail).b])
 return sum(ivf(v)*pm(k) for k,v in enumerate(p))/pm(0)
rr0=[]
for n in [3,4,5]:
 x=ivf(nodes[n]);rk=iv.sqrt(1-x*x); ww=(weight(n)-weight(5-n))/24
 for d in dirs:
  r=[x]+[rk*v for v in d]
  rr0.append((r,delta(r),one(C(ww))))
d=json.loads(Path('middle-reduction.json').read_text())
w=list(map(I,[0,1,0,0]));dw=delta(w)
for i,xx in enumerate(d['nodes_int']):
 q,ss=sample_qs(xx);dq=delta(q)
 vals=[]
 for s in ss:
  ds=delta(s)
  for r,dr,(ww,we) in rr0:
   zz,ee,dd,eeX=cert(q,s,r,w,dq,ds,dr,dw)
   v=float(ww.real)
   vals.append((v*zz,inflate(abs(v)*ee+we*(abs(zz)+ee)+2.**-50*abs(v*zz)),dd,eeX))
 v=float(np.sum([x[0] for x in vals]));e=float(inflate(sum(x[1] for x in vals)+2.**-43*sum(abs(x[0]) for x in vals)))
 assert abs(v-d['mark_values_float'][i])<1e-15
 print(json.dumps(dict(index=i,raw_dyadic_center=str(F(v)),error_dyadic=str(F(e)),max_factor_correction=max(x[2] for x in vals),solve_error_max=max(x[3] for x in vals))),flush=True)
