"""Analytic AP flat-toron charged/neutral paired source baseline, 4³×6."""
import numpy as np,itertools,json
import sympy as s
import anomaly_readers as A,charge_neutral_readers as C
shape=(4,4,4,6);vol=np.prod(shape);vp=np.array([1,1j,0])/np.sqrt(2);vm=vp.conj();pr=[(0,np.diag([0.,0.,1.])),(2,np.outer(vp,vp.conj())),(-2,np.outer(vm,vm.conj()))]
def matrix(h):
 vals=[]
 for p in itertools.product(*[(2*np.arange(n)+1)*np.pi/n for n in shape]):
  P=np.zeros((12,12),complex)
  for c,R in pr:
   q=np.asarray(p)+c*np.array(h)/np.array(shape);ss=np.sin(q);w=3-np.cos(q).sum();om=np.sqrt(w*w+ss@ss)
   P+=np.kron(1j*np.einsum('i,ijk->jk',ss,A.B.G)@A.CI/(om+w),R)
  vals.append((np.array(p),P))
 def center(x,y):return sum(np.exp(1j*p@(np.asarray(x)-y))*P for p,P in vals)/vol
 return center
def mat(x):return s.Matrix([[int(v.real)+s.I*int(v.imag) for v in row]for row in x])
z=s.Matrix(s.symbols('z0:4',real=True));r=(z.T*z)[0];tz=sum((z[i]*mat(A.B.G[i])*mat(A.CI) for i in range(4)),s.zeros(4))[:2,2:]
assert s.simplify(tz*tz.conjugate().T-r*s.eye(2))==s.zeros(2)
# ||neutral raw crossed matrix||_F / |B21|=2 in continuum free one-color-diagonal convention.
for name,h in [('tag1-flat',[1.5,.5,.9,.3]),('tag2-flat',[.4,1.,.5,.8]),('seed944868-flat',[1.2,.2,.6,1.4])]:
 p=matrix(h);out=[]
 for y in C.ORIGINS:
  for off in C.OFFSETS:
   x=tuple(i+j for i,j in zip(y,off));M=p(x,y);mx=C.neutral_mean(p(x,x));my=C.neutral_mean(p(y,y));cc=C.neutral_cross(M);disc=mx[:,None]*my[None,:]
   out.append(dict(x=x,y=y,offset=off,B21=A.fmt(C.charge(M,2,3,0,1)),B12=A.fmt(C.charge(M,0,1,2,3)),neutral_fixed_connected=A.fmt(cc),neutral_disconnected=A.fmt(disc),neutral_full=A.fmt(cc+disc),neutral_mean_x=A.fmt(mx),neutral_mean_y=A.fmt(my)))
 print(json.dumps(dict(name=name,holonomy=h,profiles=out)),flush=True)
