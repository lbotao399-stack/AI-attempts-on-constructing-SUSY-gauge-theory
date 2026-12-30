
import numpy as np,itertools,os,math,time
from numpy.polynomial.legendre import leggauss
from scipy import fft as spfft
np.set_printoptions(precision=16)
N=int(os.getenv("N","32"));shape=(N,)*4;V=N**4
seps=np.array([int(x)for x in os.getenv("SEPS","8,12,16").split(",")]);assert np.all((seps>0)&(seps<=N//2))
coords=np.stack(np.indices(shape,dtype=np.int32),axis=-1).reshape(V,4)
ap=(2*coords+1)*(np.pi/N);si=np.sin(ap);B=3-np.sum(np.cos(ap),axis=1);omega=np.sqrt(B*B+np.sum(si*si,axis=1));h=omega+B
assert omega.min()>1-1e-12 and omega.max()<7+1e-12
fbase0=(si[:,0]/h).reshape(shape)
eps=np.zeros((4,4,4,4))
for ids in itertools.permutations(range(4)):eps[ids]=(-1)**sum(ids[i]>ids[j]for i in range(4)for j in range(i+1,4))
# Representatives under spatial permutations (σ,μ), multiplicity6,3,3.
rep=[(0,1),(3,0),(0,3)]
pairs=[(sig,mu,*[j for j in range(4)if j not in(sig,mu)])for sig,mu in rep]
# Positive spatial permutations preserve time separation, axial pseudovector det parity.
maps={}
for j,(sig,mu) in enumerate(rep):
 for pi in itertools.permutations(range(3)):
  p4=pi+(3,);target=(p4[sig],p4[mu]);inv=tuple(np.argsort(p4));sgn=(-1)**sum(pi[a]>pi[b]for a in range(3)for b in range(a+1,3))
  maps[target]=(j,inv,sgn)
assert len(maps)==12
intervals=[(0.,4.,35),(4.,8.5,17),(8.5,20.,21)]
nodes=[];weights=[];err=0.
for a,b,n in intervals:
 x,w=leggauss(n);nodes.extend(a+(b-a)*(x+1)/2);weights.extend(w*(b-a)/2)
 zz=max(2,min(14,2*n/a if a else 14))
 loge=(2*n+1)*math.log(b-a)+2*n*math.log(zz)-a*zz+4*math.lgamma(n+1)-math.log(2*n+1)-3*math.lgamma(2*n+1)
 err+=math.exp(loge)
neg=np.ravel_multi_index(((-coords)%N).T,shape)


# Fα(x)= i exp(iπ Σx/N) Rα(x), with R real and AP in coordinate x.
# By parity Rα(-x)=-Rα(x). The two AP phase factors in cross-correlation cancel,
# leaving real accumulated Fourier coefficients; AP shifts must retain seam minus signs.
acc=np.zeros((len(seps),3)+shape,float)
tw=np.exp(-1j*np.pi*np.sum(coords,axis=1)/N).reshape(shape)
def apshift(A,delta,axis):
 # returns A(x+delta), AP wrapped; |delta|<N
 R=np.roll(A,-delta,axis=axis);sl=[slice(None)]*4
 if delta>0:sl[axis]=slice(N-delta,N)
 elif delta<0:sl[axis]=slice(0,-delta)
 else:return R
 R[tuple(sl)]*=-1
 return R
t0=time.time();maximag=0.
for iz,(t,w) in enumerate(zip(nodes,weights)):
 z0=spfft.fftn(fbase0*np.exp(-t*omega).reshape(shape),workers=2)*tw
 maximag=max(maximag,np.max(abs(z0.real)))
 R0=z0.imag.copy();del z0
 R=[R0.swapaxes(0,a) for a in range(4)]
 for j,r in enumerate(seps):
  Fr=[-apshift(f,-int(r),3)for f in R]
  for k,(sig,mu,a,b) in enumerate(pairs):
   X=R[a]*apshift(Fr[b],1,mu)-R[b]*apshift(Fr[a],1,mu)
   Y=apshift(R[a],1,mu)*Fr[b]-apshift(R[b],1,mu)*Fr[a]
   acc[j,k]-=w*eps[a,mu,b,sig]*(X+Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del R0,R,Fr,X,Y
print("physical real-ish transform residual",maximag,flush=True)
# Convert final real accumulator to complex b once per component.
b=np.empty((len(seps),3,V),complex)
for j in range(len(seps)):
 for k in range(3):b[j,k]=spfft.ifftn(acc[j,k],workers=2).reshape(V)
del acc
# periodic link covariance and transverse correction.
w=1-np.exp(2j*np.pi*coords/N);la=np.sum(abs(w)**2,axis=1);mask=la>1e-12
norm=np.zeros(len(seps));maxre=maxtr=maxdirect=maxorbit=0.
for j,r in enumerate(seps):
 reps=b[j];totalnorm=sum(mult*np.sum(abs(reps[k,mask])**2/la[mask])for k,mult in enumerate([6,3,3]))
 correction=0.
 for sig in range(4):
  tr=np.zeros(V,complex)
  for mu in range(4):
   if mu==sig:continue
   k,inv,sgn=maps[(sig,mu)]
   bt=sgn*reps[k].reshape(shape).transpose(inv).reshape(-1)
   tr+=bt*w[:,mu]
  maxtr=max(maxtr,np.max(abs(tr)));correction+=np.sum(abs(tr[mask])**2/la[mask]**2)
 norm[j]=192/V*(totalnorm-correction)
 maxre=max(maxre,np.max(abs(reps[:,neg]-reps.conj())))
 # direct exact samples on representative and random transformed components
 rng=np.random.default_rng(147+N)
 ks=np.vstack((rng.integers(0,N,size=(4 if N<=32 else 2,4)),np.eye(4,dtype=int)[:2],np.ones((1,4),int)*N//2))
 phase=np.exp(-1j*ap[:,3]*r)/V
 for i,k0 in enumerate(ks):
  shift=np.ravel_multi_index(((coords+k0)%N).T,shape);sp=si[shift];sq=si;den=(omega[shift]+omega)*h[shift]*h
  vb=(np.exp(1j*ap)+np.exp(-1j*(ap+2*np.pi*k0/N)))/2
  ir=np.ravel_multi_index(tuple(k0),shape)
  testpairs=rep if i%2==0 else [(2,0),(1,3),(3,2)]
  for sig,mu in testpairs:
   a,beta=[z for z in range(4)if z not in(sig,mu)]
   exact=np.sum(phase*eps[a,mu,beta,sig]*(sp[:,a]*sq[:,beta]-sp[:,beta]*sq[:,a])*vb[:,mu]/den)
   k,inv,sgn=maps[(sig,mu)];val=sgn*reps[k].reshape(shape).transpose(inv)[tuple(k0)]
   maxdirect=max(maxdirect,abs(exact-val))
P03=-np.mean(si[:,3,None]*np.sin(ap[:,3,None]*seps)/h[:,None],axis=0);M0=3*P03**2
L=np.mean(np.cos(ap[:,0,None])*np.cos(ap[:,1,None])*si[:,3,None]*np.sin(ap[:,3,None]*seps)/(omega*h*h)[:,None],axis=0)
harm=48*L*L/V;ratio=(norm+harm)/(4*M0)
Pcont=1/(np.pi**2*seps.astype(float)**3)
print("FINAL N",N,"seps",seps,"P03",P03,"P03/infinite leading",-P03/Pcont,"M0",M0,flush=True)
print("norm",norm,"harm",harm,"L",L,"total",norm+harm,"ratio beta(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
print("norm*r^6",norm*seps.astype(float)**6,"norm coeff divided log",norm*seps.astype(float)**6/np.log(seps),"harm frac",harm/(norm+harm),flush=True)
print("checks reality",maxre,"transverse",maxtr,"direct reconstructed sample residual",maxdirect,"Gauss bound",err,"tail",math.exp(-40)/2,"sec",time.time()-t0,flush=True)


