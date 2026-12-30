# Matrix and scalar fixed-L large-age limit code

Matrix:
```python

def age_asymptotic(pts,R=2,bsize=256):
 outall=[];e=0;gammae=Garray[e];T=PP@(1j*Gam@gammae/2)@PM;Fa=-T;Bplus=1j*T
 Cnu=PP@Garray@PM/2
 t0=time.time()
 for i0 in range(0,len(pts),bsize):
  p=pts[i0:i0+bsize];K,D,Di,H,Hp0,ZK,Z0,G=stationary_bands_gauge(p,R,0)
  X=PM@K@PP;XcS=PM@ZK@Gam@PP;Xt=X.conj().transpose(0,2,1);V=PM-Xt;Ri=np.linalg.inv(I+X@Xt);B0=Xt@Ri;Rprime=XcS@Xt
  BM=-1j*H@Hp0@(I-H);M=(PP+X)@PP;Mp=(I-M)@Z0@M
  sums=np.zeros((len(p),4,4,4),complex)
  for r in product(range(-R,R+1),repeat=4):
   u=p+2*pi*np.array(r);u2=np.sum(u*u,axis=1);b=np.sinc(u/(2*pi));w=np.prod(b**4,axis=1)
   x=u[:,0]/2;bp=np.zeros(len(p));ok=abs(x)>1e-8;bp[ok]=(x[ok]*np.cos(x[ok])-np.sin(x[ok]))/(2*x[ok]**2);bp[~ok]=-x[~ok]/6
   wp=4*b[:,0]**3*bp*np.prod(b[:,1:]**4,axis=1)
   Xu=PM@(-2j*np.einsum('nm,mab->nab',u,Garray)/u2[:,None,None])@PP
   E=-w[:,None,None]*V@Ri@Xu;F=w[:,None,None]*Xu@PP@H
   Ed=-V@Ri@(wp[:,None,None]*Xu-w[:,None,None]*Rprime@Ri@Xu)
   Fd=Xu@(wp[:,None,None]*PP@H-w[:,None,None]*B0@XcS@PP@H)
   Cf=E[:,None]@Cnu[None];Cb=Cnu[None]@F[:,None]
   Zf=Ed[:,None]@Cnu[None];Zb=Cnu[None]@Fd[:,None]
   sums[:,0]+=np.sum(Cb@BM[:,None]@Cf,axis=1)
   sums[:,1]+=np.sum(Cb@M[:,None]@Zf,axis=1)
   sums[:,2]+=np.sum(Zb@M[:,None]@Cf,axis=1)
   sums[:,3]+=np.sum(Cb@Mp[:,None]@Cf,axis=1)
  vals=2/kap*np.stack([np.einsum('ij,nij->n',Bplus.conj(),sums[:,0])/np.vdot(Bplus,Bplus),*[np.einsum('ij,nij->n',Fa.conj(),sums[:,j])/np.vdot(Fa,Fa) for j in range(1,4)]],axis=1)
  outall.append(vals)
 vals=np.concatenate(outall);pa=-vals[:,0]+np.sum(vals[:,1:],axis=1)
 print('AGE ASYMPTOTIC',len(pts),R,'terms',np.mean(vals,axis=0),'pa',np.mean(pa),'std',np.std(pa.real),'sec',time.time()-t0,flush=True)
 return pa
from scipy.stats import qmc
for N,R in [(6,1),(8,1),(6,2)]:
 pts=(2*pi*(np.array(list(product(range(N),repeat=4)))+.5)/N-pi)
 age_asymptotic(pts,R)
pts=2*pi*qmc.Sobol(4,scramble=True,seed=8275).random_base2(10)-pi
p=age_asymptotic(pts,2);print('asympt half',np.mean(p[:512]),np.mean(p[512:]),flush=True)

```

Scalar:
```python

def asym_scalar(pts,R=2):
 N=len(pts);v=np.zeros((N,4));z=np.zeros_like(v);y=np.zeros_like(v);A=np.zeros((N,4,4));Aw=A.copy();b=np.zeros(N);bw=b.copy();z2=np.zeros_like(v)
 for r in product(range(-R,R+1),repeat=4):
  u=pts+2*pi*np.array(r);u2=np.sum(u*u,axis=1);inv=1/u2;bs=np.sinc(u/(2*pi));x=u[:,0]/2
  bp=(x*np.cos(x)-np.sin(x))/(2*x*x);bpp=(-x*x*np.sin(x)-2*x*np.cos(x)+2*np.sin(x))/(4*x*x*x)
  w2=np.prod(bs**8,axis=1);w2p=8*bs[:,0]**7*bp*np.prod(bs[:,1:]**8,axis=1);w2pp=(56*bs[:,0]**6*bp*bp+8*bs[:,0]**7*bpp)*np.prod(bs[:,1:]**8,axis=1)
  v+=2*(w2*inv)[:,None]*u;z+=2*(w2p*inv)[:,None]*u;z2+=2*(w2pp*inv)[:,None]*u
  A+=(w2*inv*inv)[:,None,None]*u[:,:,None]*u[:,None,:];Aw+=(w2p*inv*inv)[:,None,None]*u[:,:,None]*u[:,None,:];b+=w2*inv;bw+=w2p*inv
 y=2*b[:,None]*np.array([1,0,0,0])-4*A[:,:,0];d=y+z;r=1+np.sum(v*v,axis=1)
 wvec=2*np.sum(v*z,axis=1)[:,None]*v-np.sum(v*v,axis=1)[:,None]*z
 h=-2*np.sum(d*y,axis=1)/r**2
 extra0=-4*(2*np.sum(Aw[:,:,0]*v,axis=1)-bw*v[:,0])/r
 extra1=-2*np.sum(y*wvec,axis=1)/r**2
 pa=(-h+extra0+extra1)*2
 lpp=2*(np.sum(z*z,axis=1)+np.sum(v*z2,axis=1))/r-4*np.sum(v*z,axis=1)**2/r**2
 pos=2*np.sum(y*y,axis=1)/r**2
 pp=(pos-lpp)*2
 print('scalar asym',len(pts),R,'h',np.mean(2*h),'extra',np.mean(2*(extra0+extra1)), 'pa',np.mean(pa),'min',pa.min(),'posint',np.mean(pos),'logcurv',np.mean(lpp),'after IBP',np.mean(pp),'min',pp.min(),flush=True)
 return pa,pp
for N in [6,8,12,20]:
 pts=(2*pi*(np.array(list(product(range(N),repeat=4)))+.5)/N-pi)
 # process chunks for N20
 out=[];out2=[]
 for j in range(0,len(pts),100000):
  x,y=asym_scalar(pts[j:j+100000],1);out.extend(x);out2.extend(y)
 if N==20:print('N20 overall',np.mean(out),np.mean(out2),flush=True)

```
