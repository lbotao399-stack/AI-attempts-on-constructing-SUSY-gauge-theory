"""Independent AP Fourier toron bare scalar derivative at mathematically flat start."""
import numpy as np,itertools,json
import anomaly_readers as A
shape=(4,4,4,6);vol=np.prod(shape);P0=np.diag([0.,0.,1.]);vp=np.array([1,1j,0])/np.sqrt(2);vm=vp.conj();PR=[(0,P0),(2,np.outer(vp,vp.conj())),(-2,np.outer(vm,vm.conj()))]
def blocks(h):
 spec=[]
 for p in itertools.product(*[(2*np.arange(n)+1)*np.pi/n for n in shape]):
  M=np.zeros((12,12),complex)
  for c,Q in PR:
   q=np.asarray(p)+c*np.array(h)/np.array(shape);ss=np.sin(q);w=3-np.cos(q).sum();om=np.sqrt(w*w+ss@ss)
   M+=np.kron(1j*np.einsum('i,ijk->jk',ss,A.B.G)@A.CI/(om+w),Q)
  spec.append((np.array(p),M))
 def center(x,y):
  return sum(np.exp(1j*p@(np.asarray(x)-y))*M for p,M in spec)/vol
 return center
origin=((0,0,0,0),(1,1,1,1));offs=((1,1,0,0),(1,0,1,1),(0,1,1,2),(2,1,0,1),(1,1,1,3))
for seed,h in ((944861,[.9,1.1,1.3,1.2]),(944862,[1.5,.5,.9,.3])):
 center=blocks(h);out=[]
 for y in origin:
  for off in offs:
   x=tuple(a+b for a,b in zip(y,off));D=[]
   for mu in range(4):
    xp=list(x);xm=list(x);xp[mu]=(xp[mu]+1)%shape[mu];xm[mu]=(xm[mu]-1)%shape[mu];D.append((A.B21(center(xp,y))-A.B21(center(xm,y)))/2)
   d=np.array([sum(A.T[mu,1,b]*D[mu] for mu in range(4)) for b in (2,3)])
   out.append(dict(y=y,x=x,offset=off,derivative=A.fmt(d),B21=A.fmt(A.B21(center(x,y)))))
 print(json.dumps(dict(seed=seed,full_holonomy=h,profiles=out,flat_JLambda_exact_zero=True)),flush=True)
