"""Finite ideal literal overlap q' via exact separable scalar Clifford determinant + Laplace/FFT.
Quadrature has analytic absolute error bound; this NumPy FFT implementation is floating diagnostic, not interval certificate."""
import numpy as np,itertools as it,math,time,os
from pathlib import Path
N=int(os.environ.get('NF','12'));L=3;AX=1;h=1/8;jmin=-256;jmax=32;axes=tuple(range(1,5))
def eps(p):return (-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5))
specs=[];keys=set();pairs=set()
for mu,nu in it.combinations(range(4),2):
 for a,b,d in it.product([0,AX+1],[0,mu+1],[0,nu+1]):
  if len({a,b,d})<3:continue
  c,f=[i for i in range(5)if i not in [a,b,d]]
  for sw in [0,1]:
   C,F=(c,f)if sw==0 else(f,c)
   for sb,sd in it.product(range(2),repeat=2):
    # v_0=sin(ell-k/2)=sin ell cos(k/2)-cos ell sin(k/2)
    # v_mu=cos(ell-k/2)=cos ell cos(k/2)+sin ell sin(k/2)
    fac=[(AX,int(a!=0)),(mu,int(b!=0)^sb),(nu,int(d!=0)^sd)]
    if F>0:fac.append((F-1,0))
    key=(tuple(sorted(fac)),F==0)
    coef=eps([a,b,c,d,f])*(-1 if sw else 1)*(-1 if sb and b==0 else 1)*(-1 if sd and d==0 else 1)
    keys.add(key);pairs.add((key,C));specs.append((mu,nu,key,C,sb,sd,coef))
keys=sorted(keys);pairs=sorted(pairs);ki={k:i for i,k in enumerate(keys)};pi={p:i for i,p in enumerate(pairs)}
Aidx=np.array([ki[k]for k,c in pairs]);Bidx=np.array([c for k,c in pairs])
grid=np.meshgrid(*[2*np.pi*(np.arange(N)+.5)/N]*4,indexing='ij',sparse=True)
S=[np.sin(x)for x in grid];C=[np.cos(x)for x in grid];w=3-sum(C);e=np.sqrt(w*w+sum(x*x for x in S));assert e.min()>=1-1e-13 and e.max()<=7+1e-13
shape=(N,)*4
A=np.array([np.broadcast_to((w if hw else 1.)*math.prod((C[a]if c else S[a])for a,c in fac),shape)for fac,hw in keys])
B=np.array([np.broadcast_to(x,shape)for x in [w]+S]);acc=np.zeros((len(pairs),N,N,N,N//2+1),complex)
t0=time.time()
for i,jj in enumerate(range(jmin,jmax+1)):
 t=math.exp(h*jj);E=np.exp(-t*e)
 FA=np.fft.rfftn(A*(h*t*(t/e**2+1/e**3)*E),axes=axes)
 FB=np.fft.rfftn(B*(E/e),axes=axes)
 acc+=FA[Aidx]*FB[Bidx].conj()
 if i%50==0:print('node',i,'elapsed',time.time()-t0,flush=True)
corr=np.fft.irfftn(acc,s=shape,axes=axes)/N**4
# ordered determinant with -2 prefactor. Signed wave k in [-pi,pi).
kgrid=np.meshgrid(*[2*np.pi*((np.arange(N)+N//2)%N-N//2)/N]*4,indexing='ij',sparse=True)
cs=[np.cos(x/2)for x in kgrid];sn=[np.sin(x/2)for x in kgrid];ord=np.zeros(shape+(4,4))
for mu,nu,key,c,sb,sd,coef in specs:
 ord[...,mu,nu]+=-2*coef*corr[pi[key,c]]*(sn[mu]if sb else cs[mu])*(sn[nu]if sd else cs[nu])
neg=(-np.arange(N))%N
# For even N, inverse Nyquist sign must flip external half-angle factor if representative k=-pi maps -k=+pi.
# Compute reversed ordered F_muν(-k) by same corr at wrapped neg index, but use cos(-k/2), sin(-k/2).
rev=np.zeros_like(ord)
for mu,nu,key,c,sb,sd,coef in specs:
 rr=corr[pi[key,c]][np.ix_(neg,neg,neg,neg)]
 rev[...,mu,nu]+=-2*coef*rr*((-sn[mu])if sb else cs[mu])*((-sn[nu])if sd else cs[nu])
Aq=(ord-rev)/L;Aq-=Aq.swapaxes(-1,-2)
# Uniform quadrature error bound by analytic strip a=pi/4: integral |g_n(x+ia)| dx = Gamma(n)/(s cos a)^n.
# Error of infinite trapezoid <=2 Gamma(n)/(2*cos a)^n/(exp(2pi a/h)-1); tails left geometric, right monotone integral.
aa=np.pi/4;errs=[]
for n in [1,2]:
 strip=2*math.factorial(n-1)/(2*np.cos(aa))**n/math.expm1(2*np.pi*aa/h)
 left=h*math.exp(n*h*(jmin-1))/(1-math.exp(-n*h))
 t=math.exp(h*jmax);right=math.exp(-2*t)*(1/2 if n==1 else t/2+1/4)
 errs.append(strip+left+right)
qerr=4/L*sum(errs)
print('N',N,'keys',len(keys),'pairs',len(pairs),'nodes',jmax-jmin+1,'quadrature errors',errs,'q entry analytic truncation bound',qerr,'elapsed',time.time()-t0,flush=True)
name=Path(__file__).with_name('q_scalar_fft_fine'+str(N)+'_dec27.npz');np.savez(name,Aq=Aq,N=N,L=L,h=h,jmin=jmin,jmax=jmax,qerr=qerr)
# Compare complete previously computed direct analytic q when available, phase undo.
p=Path(__file__).with_name('q_profile_fine'+str(N)+'_analytic_dec27.npz')
if p.exists():
 d=np.load(p);old=d['Q'];mom=d['mom'];k=2*np.pi*mom/N
 qold=(-1j*np.exp(.5j*(k[:,:,None]-k[:,None,:]))*old).real
 vals=Aq[tuple((mom%N).T)]
 print('direct analytic max error',np.max(abs(vals-qold)),'max magnitude',np.max(abs(qold)),flush=True)
 assert np.max(abs(vals-qold))<1e-10
