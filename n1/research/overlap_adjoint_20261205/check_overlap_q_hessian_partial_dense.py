"""Independent literal overlap finite difference. Background depends only x1,x3,
in Cartan links 2,4. Exact partial Fourier and color reduction to 64x64 matrices
on 4^4 AP, not perturbative eigenprojector Hessian.
"""
import numpy as np,itertools as it
from check_overlap_q_hessian import G,Gamma,hessian
n=4; shape=(n,)*4; cells=list(it.product(range(n),repeat=2));lut={x:i for i,x in enumerate(cells)}
P=np.pi/2;I=np.eye(4); mom=2*np.pi*(np.arange(n)+.5)/n
phase=np.exp(-1j*P*np.array([sum(x) for x in cells]));N=4*n*n
def actual(t,s):
 density=np.zeros(n*n)
 for k2,k4 in it.product(mom,repeat=2):
  for charge in [-1,0,1]:
   h0=3*np.eye(N,dtype=complex)
   for x in cells:
    i=4*lut[x];x1,x3=x
    for k,m,theta in [(k2,1,t*np.cos(P*x1)),(k4,3,s*np.cos(P*x3))]:
     z=np.exp(1j*(k+charge*theta))
     h0[i:i+4,i:i+4]+=(G[m]-I)/2*z+(-G[m]-I)/2*z.conjugate()
    for local,m in [(0,0),(1,2)]:
     y=list(x);y[local]=(y[local]+1)%n;j=4*lut[tuple(y)]
     seam=-1 if x[local]==n-1 else 1
     h0[i:i+4,j:j+4]+=seam*(G[m]-I)/2
     h0[j:j+4,i:i+4]+=seam*(-G[m]-I)/2
   H=np.tile(np.diag(Gamma),n*n)[:,None]*h0; assert np.max(abs(H-H.conj().T))<1e-13
   w,u=np.linalg.eigh(H);assert min(abs(w))>.5
   density+=np.sum(abs(u[:,w<0])**2,axis=1).reshape(n*n,4).sum(axis=1)/(n*n)
 return np.dot(phase,density-6)/(n*n)
z=hessian(shape,(P,0,0,0),(0,0,P,0),1,3);print('literal allowed AP momentum Hessian',z)
assert abs(z)>1e-4
entries=[]
for h in [.01,.005,.0025,.00125]:
 dense=(actual(h,h)-actual(h,-h)-actual(-h,h)+actual(-h,-h))/h**2
 # Mixed FD divide 4h²; requested exp mode coefficient cos×cos=1/4, multiply4.
 entries.append(dense)
 print('partial dense h',h,dense,'err',dense-z,flush=True)
assert abs(entries[-1]-z)<1e-7
