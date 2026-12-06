# Native seam numerical inertia pilot, 21:42 UTC

Actual native adjoint H_W with AP time, M=1, identity exterior and only one temporal seam varying by a radial rational quaternion map is tested, using Float64 SciPy. L denotes spatial extent in each of three directions; T is time extent. q(x)=(|x|²-u²,2ux)/(|x|²+u²), u=(1-|x|²)^k on the unit ball, q=1 elsewhere, x=(lattice location−center)/R. This is a pilot, not a physical collar pass or exact reduced Pfaffian certificate.

Let H_U=H_0+E K E* with E local seam range embedded in the full spin/color lattice, using the nonzero local endpoint eigenspaces so K invertible. Set B=K^-1+E*H_0^-1E. Congruence of [[H_0,E],[E*,-K^-1]] using either invertible diagonal block yields n_-(H_U)-n_-(H_0)=n_+(B)-n_+(K^-1). Native overlap index is −Tr sign H_U/2, i.e. this difference since the free trace vanishes. K^-1 has positive and negative counts equal at each seam site. Free H_0^-1 from free AP Fourier symbol H_W(p)/[(sum(1-cos p)-M)^2+sum sin²p]. For exact future arithmetic build E via rational rank factorization of the local sparse perturbation (not eigenspaces); H_0 in real space is Gaussian rational with AP ± signs, so selected inverse and reduced inertia admit exact rational arithmetic. Finite-rank dimension eight per changed adjoint link when not identity, vs ambient 12 L³ T.

Direct dense H_U cross-check: (L,T,R,k)=(4,3,1.75,1), direct index 0 (min abs H_U eigenvalue 0.5336014457535371), agrees reduced index 0 (rank 208, min abs B eigenvalue 0.27999225). For (7,4,2.75,1), rank640, max plaquette cost 0.63615577, index0, min abs B0.17703974. For (9,4,3.75,1), rank2000, cost0.47226001, index0, min abs B0.032499352. For (9,4,3.75,3), rank2000, cost0.72803015, index0, min abs B0.18569687. For (9,4,3.75,6), rank1616, cost1.28662164, index0, min abs B0.27611793. For (11,4,4.75,1), rank3680, cost0.34471439, index −4, min abs B0.04260758. All nontrivial runs exceed the 1/120 physical plaquette cost collar; the successful sign-index pilot does not certify an admitted configuration nor minimum overlap nullity. The pilot demonstrates numerical topology of a nearby rational map at small size without expensive whole-volume spectral calculations.

Reproducer:
```python

import numpy as np, scipy.linalg as la, sys, time
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1.,-1.])]
Z=np.zeros((2,2)); I=np.eye(2)
G=[np.block([[Z,-1j*p],[1j*p,Z]]) for p in P]+[np.block([[Z,I],[I,Z]])]
g5=G[0]@G[1]@G[2]@G[3]
hp=np.kron(g5@(np.eye(4)-G[3])/2,np.eye(3))
e=np.eye(3)
def rot(q):
 a,b=q[0],q[1:]
 x,y,z=b
 cross=np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
 return (a*a-b@b)*e+2*np.outer(b,b)+2*a*cross
def quat(x,k):
 s=1-x@x
 if s<=0: return np.r_[1.,0,0,0]
 u=s**k
 return np.r_[x@x-u*u,2*u*x]/(x@x+u*u)
def calc(L,T,R,k,M):
 ts=time.time()
 coords=np.indices((L,L,L)).reshape(3,-1).T
 xs=coords-L//2
 qs=np.stack([quat(x/R,k) for x in xs])
 links=[(tuple(x),rot(q)-e) for x,q in zip(coords,qs) if np.linalg.norm(rot(q)-e)>1e-13]
 qgrid=qs.reshape([L]*3+[4])
 maxp=max(np.max(1-np.sum(qgrid*np.roll(qgrid,1,axis=j),axis=-1)) for j in range(3))
 pv=[2*np.pi*np.fft.fftfreq(L)]*3+[2*np.pi*(np.fft.fftfreq(T)+.5/T)]
 p=np.meshgrid(*pv,indexing='ij'); w=sum(1-np.cos(y) for y in p)-M
 den=w*w+sum(np.sin(y)**2 for y in p)
 h=(w[...,None,None]*g5+sum(np.sin(y)[...,None,None]*(1j*g5@g) for y,g in zip(p,G)))/den[...,None,None]
 kern=np.fft.ifftn(h,axes=(0,1,2,3))*np.exp(1j*np.pi*np.arange(T)/T)[None,None,None,:,None,None]
 local=[]
 Kp=0
 for x,A in links:
  C=hp@np.kron(np.eye(4),A)
  K=np.block([[np.zeros((12,12)),C],[C.conj().T,np.zeros((12,12))]])
  ev,V=la.eigh(K)
  jj=np.abs(ev)>1e-10
  if np.any(jj):
   local.append((x,ev[jj],V[:,jj]))
   Kp+=sum(ev[jj]>0)
 D=sum(len(j[1]) for j in local)
 if not D:
  print('NO UPDATE',L,T,R,k,M,maxp,flush=True);return
 B=np.zeros((D,D),complex)
 cs=np.cumsum([0]+[len(j[1]) for j in local])
 for j,(x,a,U) in enumerate(local):
  for l in range(j+1):
   y,b,V=local[l]
   z=tuple((np.array(x)-y)%L)
   def get(time):
    return np.kron(kern[z+(time%T,)]*((-1.)**(time//T)),e)
   Q=np.block([[get(0),get(T-1)],[get(1-T),get(0)]]) # seam row at T-1, column 0
   if j==l: C=U.conj().T@Q@V+np.diag(1/a)
   else: C=U.conj().T@Q@V
   B[cs[j]:cs[j+1],cs[l]:cs[l+1]]=C
   if j!=l:B[cs[l]:cs[l+1],cs[j]:cs[j+1]]=C.conj().T
 ev=la.eigvalsh(B,check_finite=False,overwrite_a=True,driver='evr')
 print(f'{L=} {T=} {R=} {k=} {M=} rank={D} cap={maxp:.8f} index={sum(ev>0)-Kp} minB={min(abs(ev)):.8g} sec={time.time()-ts:.2f}',flush=True)
for s in sys.argv[1:]:
 L,T,R,k,M=s.split(',')
 calc(int(L),int(T),float(R),int(k),float(M))

```
