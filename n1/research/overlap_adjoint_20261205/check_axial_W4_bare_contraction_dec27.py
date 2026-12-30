import numpy as np,itertools as it,runpy
from pathlib import Path
from math import pi
m=runpy.run_path(str(Path(__file__).with_name('check_overlap_q_hessian.py')));G=m['G'];Gam=m['Gamma'];I=m['I'];spec=m['spec'];vert=m['vert']
def Pgrad(p,mu):
 w=3-np.sum(np.cos(p),axis=-1); ss=np.sin(p); cc=np.cos(p)
 H=Gam@(w[:,None,None]*I+1j*np.einsum('nm,mab->nab',ss,G))
 dH=Gam@(ss[:,mu,None,None]*I+1j*cc[:,mu,None,None]*G[mu])
 om=np.sqrt(w*w+np.sum(ss*ss,axis=-1))
 dom=(w*ss[:,mu]+ss[:,mu]*cc[:,mu])/om
 return (dH/om[:,None,None]-H*dom[:,None,None]/om[:,None,None]**2)/2
def run(N,p):
 k=np.array(list(it.product(*[2*pi*np.arange(N)/N]*4)))
 k=k[np.sum(4*np.sin(k/2)**2,axis=1)>1e-13]
 q=k+p
 op,Ep=spec(p[None]); oq,Eq=spec(q)
 Bp=1j*Ep[0][0]@Pgrad(p[None],0)[0]@Ep[1][0]
 Bq=-1j*Eq[1]@Pgrad(q,0)@Eq[0]
 R=np.zeros((4,4),complex)
 den=(op[0]+oq)[:,None,None]
 for nu in range(4):
  # midpoint source vertex: p -> q then q -> p; actual adj color -C_A supplies plus 2
  Cqp=(Eq[0]@vert(np.repeat(p[None],len(k),axis=0),k,nu)@Ep[1][0])/den if False else None
  # vert() takes fixed shift; vectorize shifts directly
  theta=p[nu]+k[:,nu]/2
  V=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)
  Cqp=Eq[0]@V@Ep[1][0]/den
  Cpq=Ep[0][0]@V@Eq[1]/den  # same midpoint, inverse hop gauge generator stripped
  R+=2*np.sum((Cpq@Bq@Cqp)/np.sum(4*np.sin(k/2)**2,axis=1)[:,None,None],axis=0)/N**4
 proj=np.vdot(Bp,R)/np.vdot(Bp,Bp)
 print(N,p.tolist(),proj,'residual',np.linalg.norm(R-proj*Bp),flush=True)
for N in [4,6,8,12,16,24,32]:
 run(N,np.zeros(4))
 if N<17:run(N,np.full(4,pi/N))

