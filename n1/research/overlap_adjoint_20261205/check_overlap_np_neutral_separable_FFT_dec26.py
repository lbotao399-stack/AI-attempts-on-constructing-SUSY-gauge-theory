
import numpy as np,itertools,os,math,time
from numpy.polynomial.legendre import leggauss
np.set_printoptions(precision=16)
N=int(os.getenv("N","4"));shape=(N,)*4;V=N**4
seps=np.array([int(x)for x in os.getenv("SEPS","1,2").split(",")]);assert np.all((seps>0)&(seps<=N//2))
nquad=int(os.getenv("QUAD","128"));T=20
coords=np.stack(np.indices(shape),axis=-1).reshape(V,4);kp=2*np.pi*coords/N;ap=kp+np.pi/N
si=np.sin(ap);B=3-np.sum(np.cos(ap),axis=1);omega=np.sqrt(B*B+np.sum(si*si,axis=1));h=omega+B
assert omega.min()>1-1e-12 and omega.max()<7+1e-12
fbase=(si/h[:,None]).T.reshape((4,)+shape)
eg=np.zeros((4,4,4,4))
for ids in itertools.permutations(range(4)):eg[ids]=(-1)**sum(ids[i]>ids[j]for i in range(4)for j in range(i+1,4))
pairs=[(sigma,mu,*[i for i in range(4)if i not in (sigma,mu)])for sigma in range(4)for mu in range(4)if sigma!=mu]
nodes,weights=leggauss(nquad);nodes=T*(nodes+1)/2;weights*=T/2
neg=np.ravel_multi_index(((-coords)%N).T,shape)
acc=np.zeros((len(seps),12,V),complex)
arrAxes=(1,2,3,4)
pref1=np.exp(1j*np.pi*(1-seps)/N);pref2=np.exp(-1j*np.pi*(1+seps)/N)
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 F=np.fft.fftn(fbase*np.exp(-t*omega).reshape(shape)[None,...],axes=arrAxes)
 Fflat=F.reshape(4,V);Fn=Fflat[:,neg].reshape((4,)+shape)
 Fplus=[np.roll(F,-1,axis=mu+1).reshape(4,V)for mu in range(4)]
 for j,r in enumerate(seps):
  Fr=np.roll(Fn,int(r),axis=4)
  Frflat=Fr.reshape(4,V)
  Frminus=[np.roll(Fr,-1,axis=mu+1).reshape(4,V)for mu in range(4)]
  for k,(sig,mu,a,b) in enumerate(pairs):
   X=Fflat[a]*Frminus[mu][b]-Fflat[b]*Frminus[mu][a]
   Y=Fplus[mu][a]*Frflat[b]-Fplus[mu][b]*Frflat[a]
   acc[j,k]+=w*eg[a,mu,b,sig]*(pref1[j]*X+pref2[j]*Y)/(2*V)
 if iz in [0,nquad//4-1,nquad//2-1,3*nquad//4-1,nquad-1]:print("progress",N,iz+1,"/",nquad,"sec",time.time()-t0,flush=True)
b=np.fft.ifftn(acc.reshape((len(seps),12)+shape),axes=(2,3,4,5)).reshape(len(seps),12,V)
del acc
w=1-np.exp(1j*kp);la=np.sum(abs(w)**2,axis=1);mask=la>1e-12
norm=np.zeros(len(seps));maxre=0.;maxtr=0.;maxdirect=0.
for j,r in enumerate(seps):
 bmat=np.zeros((V,4,4),complex)
 for k,(sig,mu,a,beta) in enumerate(pairs):bmat[:,sig,mu]=b[j,k]
 trans=np.einsum('ksm,km->ks',bmat,w)
 norm[j]=192/V*np.sum((np.sum(abs(bmat[mask])**2,axis=(1,2))-np.sum(abs(trans[mask])**2,axis=1)/la[mask])/la[mask])
 maxre=max(maxre,np.max(abs(bmat[neg]-bmat.conj())))
 maxtr=max(maxtr,np.max(abs(trans)))
 # Direct exact closed finite sum on 12 random momenta, plus lowest modes and Nyquist.
 rng=np.random.default_rng(147+N)
 ks=np.vstack((rng.integers(0,N,size=(12,4)),np.eye(4,dtype=int),np.ones((1,4),int)*N//2))
 phase=np.exp(-1j*ap[:,3]*r)/V
 for k0 in ks:
  shift=np.ravel_multi_index(((coords+k0)%N).T,shape);sp=si[shift];sq=si;den=(omega[shift]+omega)*h[shift]*h
  vb=(np.exp(1j*ap)+np.exp(-1j*(ap+2*np.pi*k0/N)))/2
  ir=np.ravel_multi_index(tuple(k0),shape)
  for sig,mu,a,beta in pairs:
   direct=np.sum(phase*eg[a,mu,beta,sig]*(sp[:,a]*sq[:,beta]-sp[:,beta]*sq[:,a])*vb[:,mu]/den)
   maxdirect=max(maxdirect,abs(direct-bmat[ir,sig,mu]))
phase=np.exp(-1j*ap[:,3,None]*seps)/V
P03=-np.mean(si[:,3,None]*np.sin(ap[:,3,None]*seps)/h[:,None],axis=0)
M0=3*P03**2
L=np.mean(np.cos(ap[:,0,None])*np.cos(ap[:,1,None])*si[:,3,None]*np.sin(ap[:,3,None]*seps)/(omega*h*h)[:,None],axis=0)
harm=48*L*L/V;ratio=(norm+harm)/(4*M0)
logerr=(2*nquad+1)*math.log(T)+2*nquad*math.log(14)+4*math.lgamma(nquad+1)-math.log(2*nquad+1)-3*math.lgamma(2*nquad+1)
print("FINAL N",N,"seps",seps,"P03",P03,"M0",M0,flush=True)
print("norm",norm,"harm",harm,"L",L,"total",norm+harm,"ratio beta(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
print("norm*r^6",norm*seps**6,"norm coeff divided log",norm*seps**6/np.log(seps),"harm frac",harm/(norm+harm),flush=True)
print("checks reality",maxre,"transverse",maxtr,"direct sample residual",maxdirect,"Gauss bound",math.exp(logerr) if logerr<700 else float('inf'),"tail",math.exp(-2*T)/2,"sec",time.time()-t0,flush=True)


