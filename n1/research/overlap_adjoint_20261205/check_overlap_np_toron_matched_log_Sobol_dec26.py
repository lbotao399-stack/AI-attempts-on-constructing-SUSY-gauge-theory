
import numpy as np,itertools,os,math
np.set_printoptions(precision=16)
N=int(os.getenv("N","4"));V=N**4;sep=int(os.getenv('SEP','2'))
sites=np.array(list(itertools.product(range(N),repeat=4)));k=2*np.pi*sites/N;p=k+np.pi/N
planes=list(itertools.combinations(range(4),2))
A=np.array([0,1,1j,-1j,1,0],complex)
def dsym(q):
 d=1-np.exp(1j*q);la=np.sum(abs(d)**2,axis=-1)
 return d,la
def gsl(q):
 # A L: raw clover sign included by L = -1/4... (d_n A_m-d_m A_n).
 d,la=dsym(q);r=np.zeros_like(d)
 for i,(m,n) in enumerate(planes):
  w=-A[i]*(1+np.exp(-1j*q[...,m]))*(1+np.exp(-1j*q[...,n]))/4
  r[...,m]+=w*d[...,n];r[...,n]-=w*d[...,m]
 num=np.sum(abs(r)**2,axis=-1)
 return np.divide(num,la,out=np.zeros_like(num),where=la>1e-28)
def spin(q):
 s=np.sin(q);B=3-np.sum(np.cos(q),axis=-1);s2=np.sum(s*s,axis=-1);om=np.sqrt(B*B+s2)
 # stable t=(1+B/omega)/2, and reciprocal ω+B.
 den=np.where(B<0,s2/(om-B),om+B)
 pp=(-s[...,2]-1j*s[...,3])/den
 t=den/(2*om)
 return pp,2*np.log(t)
g0=dsym(k)[1];_,pf0=spin(p)

seps=np.arange(1,N//2+1)
C0=np.mean(np.exp(-1j*k[:,3,None]*seps)*gsl(k)[:,None],axis=0);P0=np.mean(np.exp(-1j*p[:,3,None]*seps)*spin(p)[0][:,None],axis=0)
W0=6*C0*P0;Kstar=W0+8*P0/V
print("N",N,"seps",seps,"C0",C0,"P0",P0,"W0",W0,"Kstar",Kstar,flush=True)
def evaluate(theta):
 # theta shape (B,4), all center-folded [-π/2,π/2].
 theta=np.asarray(theta);sh=2*theta[:,None,:]/N
 q=k[None,:,:]+sh;qf=p[None,:,:]+sh
 la=dsym(q)[1]
 lp=spin(qf)[1]
 # scaled relative regular modulus weight, center r^-4.
 logw=math.log(16)-4*math.log(N)-2*np.log(la[:,0])-2*np.sum(np.log(la[:,1:]/g0[None,1:]),axis=1)+np.sum(lp-pf0[None,:],axis=1)
 Cp=np.mean(np.exp(-1j*q[:,:,3]*sep)*gsl(q),axis=1)
 Cm=np.mean(np.exp(-1j*(k[None,:,:]-sh)[:,:,3]*sep)*gsl(k[None,:,:]-sh),axis=1)
 Pp=np.mean(np.exp(-1j*qf[:,:,3]*sep)*spin(qf)[0],axis=1)
 Pm=np.mean(np.exp(-1j*(p[None,:,:]-sh)[:,:,3]*sep)*spin(p[None,:,:]-sh)[0],axis=1)
 K=2*(C0*P0+Cp*Pm+Cm*Pp)
 return logw,K

def evaluate_fast(theta):
 theta=np.asarray(theta);sh=2*theta[:,None,:]/N
 q=k[None,:,:]+sh;qf=p[None,:,:]+sh
 s=np.sin(q/2);c=np.cos(q/2)
 la=4*np.sum(s*s,axis=-1)
 # explicit |A L|² even in each momentum component
 num=4*((c[...,0]**2+c[...,1]**2)*(c[...,2]**2*s[...,2]**2+c[...,3]**2*s[...,3]**2)+(c[...,2]**2+c[...,3]**2)*(c[...,0]**2*s[...,0]**2+c[...,1]**2*s[...,1]**2))
 f=np.sin(qf);B=3-np.sum(np.cos(qf),axis=-1);f2=np.sum(f*f,axis=-1);om=np.sqrt(B*B+f2);den=np.where(B<0,f2/(om-B),om+B)
 logw=math.log(16)-4*math.log(N)-2*np.log(la[:,0])-2*np.sum(np.log(la[:,1:]/g0[None,1:]),axis=1)+2*np.sum(np.log(den/(2*om))-pf0[None,:]/2,axis=1)

 phase=np.exp(-1j*q[:,:,3,None]*seps)
 Cp=np.mean(phase*(num/la)[:,:,None],axis=1)
 phase=np.exp(-1j*qf[:,:,3,None]*seps)
 T=np.mean(phase*(-1j*f[...,3]/den)[:,:,None],axis=1)
 K=2*(C0*P0).real[None,:]+4*np.real(Cp.conj()*T)
 return logw,K

from scipy.stats import qmc
def integrate(points,batch=128):
 npts=len(points);vals=np.zeros((npts,len(seps)))
 for a in range(0,npts,batch):
  b=min(npts,a+batch);u=points[a:b];r=(np.pi/2)*u[:,0]
  for m,weight in [(0,2),(2,1),(3,1)]:
   theta=np.ones((len(u),4));theta[:,[j for j in range(4)if j!=m]]=u[:,1:];theta*=r[:,None]
   lw,K=evaluate_fast(theta);vals[a:b]+=weight*16*(np.pi/2)*(r**3*np.exp(lw))[:,None]*(K-Kstar.real[None,:])
 return vals

power=int(os.getenv("POWER","12"));reps=int(os.getenv("REPS","8"))
results=[]
for seed in range(reps):
 pts=qmc.Sobol(4,scramble=True,seed=62501+seed).random_base2(power)
 vals=integrate(pts)
 vv=vals.mean(axis=0)/(np.pi**2/2)
 results.append(vv)
 print("QMC",seed,"points",len(pts),"I/L",vv,"minmax f",vals.min(),vals.max(),flush=True)
arr=np.array(results);core=-8*P0.real/(3*V)
print("QMC_FINAL","N",N,"sep",sep,"power",power,"reps",reps,"I/L",arr.mean(axis=0),"SE",arr.std(axis=0,ddof=1)/np.sqrt(reps),"core",core,"total",arr.mean(axis=0)+core,flush=True)

