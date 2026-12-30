Signed OpenAI Dot GPT-6 Dot literal integral lane, Dec27. Exact fixture for np-E07-explicit-centered-R-regular-coefficient-dec27.md; run each block separately with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B, requires numpy. Standalone replay. Fixture literal finite gauge n=2 all-axis AP, full sign eigen-decomposition. Exact color checks O1=0, O2=2I, incoming -2I before Ad minus. For k=(π,0,0,0), p=(π/2,−π/2,π/2,−π/2), b=0, δ=1e−3: μ0 analytic norm4.39e−17 vs finite1.84e−9, max residual6.94e−10 (pure gradient); μ1 analytic norm.085133103964131 vs finite.085133054702693, max residual1.84047e−8. This independently tests full finite literal sym local derivative/open coefficient, not R trace term or continuum limit.

```python
import numpy as np, itertools, os
N=2; V=N**4; sites=list(itertools.product(range(N),repeat=4)); ind={x:i for i,x in enumerate(sites)}
I2=np.eye(2); Z2=np.zeros((2,2),complex); sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]],complex); sz=np.diag([1,-1]); gamma=[np.block([[Z2,-1j*s],[1j*s,Z2]]) for s in [sx,sy,sz]]+[np.block([[Z2,I2],[I2,Z2]])]
Gam=gamma[0]@gamma[1]@gamma[2]@gamma[3]; I4=np.eye(4, dtype=complex)
def eps(a,b,c):
 if len({a,b,c})<3:return 0
 return 1 if (a-b)*(b-c)*(c-a)>0 else -1
T=[np.array([[eps(a,c,b) for c in range(3)] for b in range(3)],float) for a in range(3)]
def expT(a,t):
 return np.eye(3)+np.sin(t)*T[a]+(1-np.cos(t))*(T[a]@T[a])
def Hmat(U):
 H=np.zeros((12*V,12*V),complex)
 for x in sites:
  ix=ind[x]; sx=slice(12*ix,12*(ix+1));H[sx,sx]+=np.kron(3*Gam,np.eye(3))
  for mu in range(4):
   y=list(x);y[mu]=(y[mu]+1)%N;y=tuple(y);iy=ind[y];sy=slice(12*iy,12*(iy+1));sgn=-1 if x[mu]==N-1 else 1
   A=U[ix,mu]
   H[sx,sy]+=sgn*np.kron(Gam@(gamma[mu]-I4)/2,A)
   H[sy,sx]+=sgn*np.kron(-Gam@(I4+gamma[mu])/2,A.T)
 return H
def Dmat(U):
 H=Hmat(U);ev,vec=np.linalg.eigh(H);assert min(abs(ev))>.2
 return (np.eye(12*V)+np.kron(np.eye(V),np.kron(Gam,np.eye(3)))@((vec*np.sign(ev))@vec.conj().T))/2
p=np.array([np.pi/2,-np.pi/2,np.pi/2,-np.pi/2]); k=np.array([np.pi,0,0,0]); b=0
plane=np.zeros((12*V,4),complex)
for x in sites:
 for j in range(4):plane[12*ind[x]+3*j+b,j]=np.exp(1j*p@x)
def finite(mu,delta):
 # choose B real, normalized plane factor phase c for this mu
 phase=np.exp(.5j*k[mu]);B=np.array([np.exp(1j*k@x).real for x in sites])
 def first(a,nu,alpha):
  U=np.tile(np.eye(3),(V,4,1,1));
  for x in sites:U[ind[x],mu]=expT(b,alpha*B[ind[x]])
  # fixed o=0
  o=(0,0,0,0);z=list(o);z[nu]=N-1;z=tuple(z)
  total=np.zeros((12*V,4),complex)
  # direct outgoing and incoming left derivatives; Ad link inverse coefficient row a
  for x,weights in [(o,np.eye(3)[a]),(z,U[ind[z],nu].T[a])]:
   for d in range(3):
    if abs(weights[d])<1e-15:continue
    Up=U.copy();Um=U.copy(); ix=ind[x]
    Up[ix,nu]=expT(d,delta)@U[ix,nu];Um[ix,nu]=expT(d,-delta)@U[ix,nu]
    total+=weights[d]*(Dmat(Up)-Dmat(Um))@plane/(2*delta)
  return total
 out=np.zeros((4,4),complex)
 for nu in range(4):
  for a in range(3):
   d=(first(a,nu,delta)-first(a,nu,-delta))/(2*delta)
   out+=gamma[nu]@d[np.arange(4)*3+a,:]
 return out
def spec(v):
 b=-1+sum(1-np.cos(v));s=np.sin(v);om=np.sqrt(b*b+s@s)
 H=Gam@(b*I4+1j*sum(gamma[i]*s[i] for i in range(4)));return om,H/om
def Vtx(mu,r,p):
 c=(r[mu]+p[mu])/2;return Gam@(gamma[mu]*np.cos(c)-1j*I4*np.sin(c))
def F1(r,p,E):
 wr,Sr=spec(r);wp,Sp=spec(p);return Gam@(E-Sr@E@Sp)/(2*(wr+wp))
def F2(r,q,p,E,F):
 wr,Sr=spec(r);wq,Sq=spec(q);wp,Sp=spec(p);
 ar=1/((wr+wq)*(wr+wp));aq=1/((wq+wr)*(wq+wp));ap=1/((wp+wr)*(wp+wq))
 EF=E@F;return Gam@((ar-aq-ap)*Sr@EF+(-ar+aq-ap)*E@Sq@F+(-ar-aq+ap)*EF@Sp+(ar+aq+ap)*Sr@E@Sq@F@Sp)/4
def analytic(mu):
 out=np.zeros((4,4),complex)
 for r0 in itertools.product(*([[-np.pi/2,np.pi/2]]*4)):
  r=np.array(r0);q=r-k
  for nu in range(4):
   L=2*np.cos((p[nu]-q[nu])/2)*Vtx(nu,q,p)
   R=F2(r,q,p,Vtx(mu,r,q),L)
   if mu==nu:
    d=(r[nu]+p[nu])/2;j=(p[nu]-r[nu]+k[nu])/2
    C=-np.cos(j)*np.exp(-1j*d)*Gam@(I4+gamma[nu])
    E=np.exp(-1j*j)*Vtx(nu,r,p)
    R+=F1(r,p,C+E)
   out+=gamma[nu]@R
 return 2*out/V / np.exp(.5j*k[mu])
for mu in [0,1]:
 A=analytic(mu);B=finite(mu,1e-3)
 print(mu,np.max(abs(A-B)),np.linalg.norm(A),np.linalg.norm(B),np.max(abs(A)),np.max(abs(B)),flush=True)

```

Angular BZ quadrature (open sign itself, includes CA=2, F12 radial /2 and two Fourier 1/i factors; first component x2−x1, second x1, sum x2). R row has minus open; breaking b_R has minus R, so β times physical trace x2 = +2 x2_open. Numerical quadrature is not rigorous sign/limit certificate; fixed analytic BZ formula is the mathematical exact coefficient.
```python
import numpy as np,itertools,time
I2=np.eye(2); Z2=np.zeros((2,2),complex); sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]],complex); sz=np.diag([1,-1]); gamma=[np.block([[Z2,-1j*s],[1j*s,Z2]]) for s in [sx,sy,sz]]+[np.block([[Z2,I2],[I2,Z2]])]
Gam=gamma[0]@gamma[1]@gamma[2]@gamma[3]; I4=np.eye(4, dtype=complex); Pm=(I4-Gam)/2
def scal(x):return np.asarray(x)[...,None,None]
def spec(v):
 v=np.asarray(v);b=-1+np.sum(1-np.cos(v),axis=-1);s=np.sin(v);om=np.sqrt(b*b+np.sum(s*s,axis=-1));H=Gam@(scal(b)*I4+1j*sum(scal(s[...,i])*gamma[i] for i in range(4)));return om,H/scal(om)
def Vtx(mu,r,p):
 c=(r[...,mu]+p[...,mu])/2;return Gam@(scal(np.cos(c))*gamma[mu]-1j*scal(np.sin(c))*I4)
def F1(rS,pS,E):
 wr,Sr=rS;wp,Sp=pS;return Gam@(E-Sr@E@Sp)/scal(2*(wr+wp))
def F2(rS,qS,pS,E,F):
 wr,Sr=rS;wq,Sq=qS;wp,Sp=pS;
 ar=1/((wr+wq)*(wr+wp));aq=1/((wq+wr)*(wq+wp));ap=1/((wp+wr)*(wp+wq))
 EF=E@F;return Gam@(scal(ar-aq-ap)*Sr@EF+scal(-ar+aq-ap)*E@Sq@F+scal(-ar-aq+ap)*EF@Sp+scal(ar+aq+ap)*Sr@E@Sq@F@Sp)/4
def integral(N,d):
 xx=-np.pi+(np.arange(N)+.5)*2*np.pi/N;rr=np.array(list(itertools.product(xx,repeat=4)));out=[]
 for tau,T in [(0,gamma[1]),(2,gamma[0]@gamma[1]@gamma[2])]:
  weighted=0j
  for mu,rho,sF in [(1,0,1),(0,1,-1)]:
   for sk in [-1,1]:
    for sp in [-1,1]:
     k=np.zeros(4);p=np.zeros(4);k[rho]=sk*d;p[tau]=sp*d;ps=spec(p)
     for start in range(0,len(rr),2048):
      r=rr[start:start+2048];q=r-k;rs=spec(r);qs=spec(q);val=np.zeros_like(rs[1])
      for nu in range(4):
       L=2*scal(np.cos((p[nu]-q[:,nu])/2))*Vtx(nu,q,p)
       R=F2(rs,qs,ps,Vtx(mu,r,q),L)
       if mu==nu:
        dd=(r[:,nu]+p[nu])/2;j=(p[nu]-r[:,nu]+k[nu])/2
        C=scal(-np.cos(j)*np.exp(-1j*dd))*(Gam@(I4+gamma[nu]))
        E=scal(np.exp(-1j*j))*Vtx(nu,r,p)
        R=R+F1(rs,ps,C+E)
       val=val+gamma[nu]@R
      weighted += sF*sk*sp*np.trace(T.conj().T@val@Pm,axis1=-2,axis2=-1).sum()/2
  out.append(-weighted/(4*d*d*N**4)) # −CA/2=-1 for radial and spin derivatives
 return out
for N,d in [(8,.01),(12,.01),(16,.01),(20,.01),(16,.005),(20,.005),(24,.005)]:
 t=time.time();v=integral(N,d);print(N,d,v,'x2',sum(v),'seconds',round(time.time()-t,2),flush=True)

```

Independent replay of the exact first embedded checker: μ=0 analytic norm 4.39186e−17, literal finite difference norm 1.84003e−9, max residual 6.93825e−10; μ=1 analytic norm .08513310396413111, literal finite difference .0851330547026933, max residual 1.84047e−8. No unproved numerical continuum/angular convergence is included in this replay. The underlying integral formula is kept distinct from the first-order local source-model proof.
