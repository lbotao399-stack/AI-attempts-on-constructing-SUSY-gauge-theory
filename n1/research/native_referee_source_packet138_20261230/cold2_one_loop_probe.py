# Source-level numerical probe; no certified quadrature. Exact parity chart.
import itertools as it, numpy as np, sys, time
D=4
epss=list(it.product((0,1),repeat=D))
def tree(e,i): return e[i]==0 and all(z==0 for z in e[i+1:])
def fixed(e,i): return e[i]==1 and all(e[j]==0 for j in range(D) if j!=i)
def kind(e,i): return 't' if tree(e,i) else 'v' if fixed(e,i) else 'a'
free=[(e,i) for e in epss for i in range(D) if kind(e,i)=='a']
ids={x:i for i,x in enumerate(free)}
def step(e,i):
 q=list(e);q[i]+=1
 off=tuple(z//2 for z in q);return tuple(z%2 for z in q),off
z0=(0,)*D
def link(e,i,o,sgn):
 f=[]
 if kind(e,i)=='a': f.append(('a',ids[e,i],o,1))
 if e[i]==1: f.append(('v',i,o,1))
 if sgn<0: f=[(k,j,o,-s) for k,j,o,s in reversed(f)]
 return f
plaq=[]
for e in epss:
 for i,j in it.combinations(range(D),2):
  ei,oi=step(e,i);ej,oj=step(e,j)
  plaq.append(link(e,i,z0,1)+link(ei,j,oi,1)+link(ej,i,oj,-1)+link(e,j,z0,-1))
assert len(free)==45 and len(plaq)==96
Q=np.zeros((4,4,4));Q[0,0,0]=1
for i in range(1,4):
 Q[0,i,i]=Q[i,0,i]=1; Q[i,i,0]=-1
for (i,j,k) in [(1,2,3),(2,3,1),(3,1,2)]:
 Q[i,j,k]=1;Q[j,i,k]=-1
def qm(a,b): return np.einsum('i,j,ijk->k',a,b,Q,optimize=False)
def pm(a,b):
 c=np.zeros((2,2,4),complex)
 for i,j in it.product((0,1),repeat=2):
  for k in range(i+1):
   for l in range(j+1): c[i,j]+=qm(a[k,l],b[i-k,j-l])
 return c
def prod(v):
 a=np.zeros((2,2,4),complex);a[0,0,0]=1
 for b in v:a=pm(a,b)
 return a
def DE(p):
 A=np.zeros((96,45),complex);E=np.zeros((96,4),complex)
 for n,pl in enumerate(plaq):
  for k,j,o,s in pl:
   (A if k=='a' else E)[n,j]+=s*np.exp(1j*np.dot(p,o))
 return A,E
def inv(k):
 A,_=DE(k)
 return np.linalg.inv(A.conj().T@A)
def response(p,pol=1):
 A,E=DE(p)
 a=-np.linalg.solve(A.conj().T@A,A.conj().T@E[:,pol])
 f=E[:,pol]+A@a
 return a,np.vdot(f,f).real
def facvals(x,y,sgn):
 B=np.zeros((2,2,4),complex);B[0,0,0]=1;B[1,0,1]=sgn*x;B[0,1,1]=sgn*y;B[1,1,0]=-x*y
 q=np.zeros(4);q[1]=sgn
 P1=np.array([[qm(q,B[i,j]) for j in range(2)] for i in range(2)])
 P2=np.zeros_like(B);P2[0,0,2]=sgn;P2[1,1,2]=-sgn*x*y/3
 P3=np.zeros_like(B);P3[0,0,3]=sgn;P3[1,1,3]=-sgn*x*y/3
 PP=-B
 PP2=np.zeros_like(B);PP2[0,0,0]=-1;PP2[1,1,0]=x*y/3;PP2[1,0,1]=-sgn*x/3;PP2[0,1,1]=-sgn*y/3
 return B,P1,P2,P3,PP,PP2
def local(p):
 a,q=response(p)
 records=[]
 for pl in plaq:
  base=[];der=[];af=[]
  for n,(k,j,o,s) in enumerate(pl):
   x=(a[j] if k=='a' else 1.0 if j==1 else 0)*np.exp(1j*np.dot(p,o))
   y=x.conjugate()
   fs=facvals(x,y,s);base.append(fs[0]);der.append(fs)
   if k=='a': af.append((n,j,o))
  for (i,e,oe),(j,f,of) in it.product(af,repeat=2):
   def calc(b,c):
    z=base.copy()
    if i==j:
     if b!=c:return np.zeros((2,2),complex)
     z[i]=der[i][4 if b==1 else 5]
    else:
     z[i]=der[i][b];z[j]=der[j][c]
    return -prod(z)[:,:,0]
   h1=calc(2,3)[1,0]
   w1=calc(1,1)[1,1]
   w2=calc(2,2)[1,1]
   h0=calc(1,1)[0,0]
   records.append((e,f,oe,of,h0,h1,w1,w2))
 return a,q,records
def matrices(rec,k,p):
 H=np.zeros((45,45),complex);M=H.copy();W=H.copy()
 for e,f,oe,of,h0,h1,w1,w2 in rec:
  phase=np.exp(1j*np.dot(k,np.subtract(of,oe)))
  H[e,f]+=phase*h0
  W[e,f]+=phase*(w1+2*w2)
  M[e,f]+=phase*np.exp(-1j*np.dot(p,oe))*h1
 return H,M,W
def qone(pval,N):
 p=np.array([pval,0,0,0]);a,treeq,rec=local(p)
 val=0.;errs=[]
 for k0 in it.product(range(N),repeat=4):
  k=2*np.pi*np.array(k0)/N
  H,M,W=matrices(rec,k,p);C=inv(k);Cp=inv(k+p)
  if len(errs)<1:
   A,_=DE(k)
   errs.append(float(np.max(np.abs(H-A.conj().T@A))))
  val+=0.5*np.trace(C@W-2*Cp@M@C@M.conj().T).real
 return val/N**4+2/3*np.vdot(a,a).real,treeq,errs
if __name__=='__main__':
 N=int(sys.argv[1]);pvals=[float(x) for x in sys.argv[2:]] or [0,.2]
 q0=None
 for p in pvals:
  t=time.time();q,tq,err=qone(p,N)
  if q0 is None:q0=q
  print('N,p,q1,treeq,Hcheck,seconds',N,p,q,tq,err,time.time()-t,flush=True)
  if p!=0: print('kappa raw, subtract-q0',(q)/(4*np.sin(p/2)**2),(q-q0)/(4*np.sin(p/2)**2),flush=True)
