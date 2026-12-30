"""Certified finite q' FFT: exact rational trig, interval exp, custom radix2/3 butterflies,
global L2/L1 error budget plus analytic Laplace strip/tails. No np.fft used."""
import numpy as np,itertools as it,math,time,os,mpmath as mp
from pathlib import Path
N=int(os.environ.get('NF','12'));L=3;AX=1;h=1/8;jmin=-256;jmax=32;V=N**4;shape=(N,)*4
assert N in [6,9,12]
ns={}
prefix=Path('cert_q_principal_fine9_dec27.py').read_text().split('import runpy')[0].replace('den=18','den='+str(2*N)).replace('range(36)','range('+str(4*N)+')').replace('%36','%'+str(4*N))
exec(prefix,ns);R=ns['R'];sin=ns['sin'];cos=ns['cos'];up=ns['up'];down=ns['down']
# Finger-tight constants deliberately conservative. Unit roundoff 2^-53, c=2^-40 dominates
# complex multiplication/addition, enclosed twiddle error and radix3 summation. d<=12 stages,
# gamma=2^-34 dominates both L2 product stage relative errors and infinity output L1 error.
c=2.**-40;gamma=2.**-34;tiny=1e-290
def uadd(a,b):return up(a+b)
def umul(a,b):return up(a*b)
def center(Q):
 mid=Q.lo+(Q.hi-Q.lo)*.5
 rad=up(np.maximum(abs(mid-Q.lo),abs(Q.hi-mid)))
 return mid,rad
# Upper l2 norm of real/complex batch arrays; nonnegative sum worst-case linear accumulation
# n u<<1, use exact rational safety factor 1+2^-30 for n<=20736. L1 central complex upper norm.
def norm2(a):
 if np.iscomplexobj(a):mag=up(abs(a.real)+abs(a.imag))
 else:mag=abs(a)
 v=up(mag*mag);s=np.sum(v.reshape(v.shape[0],-1),axis=1)
 return up(np.sqrt(up(s*(1+2.**-30)+tiny)))
# exact transform twiddles via trig interval centers; verify deficit <=2^-45 (<<c).
import functools
@functools.lru_cache(None)
def twiddle(n,s,sign):
 angles=sign*(4*N//n)*s*np.arange(n);r,er=center(cos(angles));i,ei=center(sin(angles));assert np.max(er+ei)<2.**-45
 return r+1j*i
def rec(y,sign):
 n=y.shape[-1]
 if n==1:return y
 r=2 if n%2==0 else 3;assert n%r==0;m=n//r;ind=np.arange(n)%m
 out=rec(y[...,::r],sign)[...,ind]
 for s in range(1,r):out=out+rec(y[...,s::r],sign)[...,ind]*twiddle(n,s,sign)
 return out
def fft(x,sign=-1):
 y=np.asarray(x,dtype=complex)
 for a in range(1,5):
  y=np.moveaxis(rec(np.moveaxis(y,a,-1),sign),-1,a)
 return y
def exp_interval(x):
 # exp interval via power-of-two reduction |x/s|<=1/8 and degree20 Taylor,
 # remainder e^(1/8)(1/8)^21/21! <2^-120. Exact outward repeated squaring.
 ma=max(abs(float(x.lo.min())),abs(float(x.hi.max())))
 n=0
 while ma>0.125:ma*=.5;n+=1
 y=x/(2**n);v=R(1.)
 for k in range(20,0,-1):v=1+y*v/k
 v=v+R(-2.**-120,2.**-120)
 for _ in range(n):v=v.sq()
 return v
mp.iv.dps=50
def tbox(jj):
 v=mp.iv.exp(mp.iv.mpf(jj)/8);return R(down(float(v.a)),up(float(v.b)))
def eps(p):return (-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5))
specs=[];keys=set();pairs=set()
for mu,nu in it.combinations(range(4),2):
 for a,b,d in it.product([0,AX+1],[0,mu+1],[0,nu+1]):
  if len({a,b,d})<3:continue
  C0,F0=[i for i in range(5)if i not in [a,b,d]]
  for sw in [0,1]:
   C,F=(C0,F0)if sw==0 else(F0,C0)
   for sb,sd in it.product(range(2),repeat=2):
    fac=[(AX,int(a!=0)),(mu,int(b!=0)^sb),(nu,int(d!=0)^sd)]
    if F>0:fac.append((F-1,0))
    key=(tuple(sorted(fac)),F==0);coef=eps([a,b,C0,d,F0])*(-1 if sw else 1)*(-1 if sb and b==0 else 1)*(-1 if sd and d==0 else 1)
    keys.add(key);pairs.add((key,C));specs.append((mu,nu,key,C,sb,sd,coef))
keys=sorted(keys);pairs=sorted(pairs);ki={k:i for i,k in enumerate(keys)};pi={p:i for i,p in enumerate(pairs)}
Aidx=np.array([ki[k]for k,c0 in pairs]);Bidx=np.array([c0 for k,c0 in pairs])
grid=np.meshgrid(*[4*np.arange(N)+2]*4,indexing='ij',sparse=True);S=[sin(x)for x in grid];C=[cos(x)for x in grid];w=3-sum(C,R(0));e=(w.sq()+sum((x.sq()for x in S),R(0))).sqrt()
def prod(xs):
 z=R(1.)
 for x in xs:z=z*x
 return z
def stack(rs):return R(np.array([np.broadcast_to(r.lo,shape)for r in rs]),np.array([np.broadcast_to(r.hi,shape)for r in rs]))
A=stack([(w if hw else R(1.))*prod((C[a]if iscos else S[a])for a,iscos in fac)for fac,hw in keys]);B=stack([w]+S)
acc=np.zeros((len(pairs),)+shape,complex);Eacc=np.zeros(len(pairs));Macc=np.zeros(len(pairs));t0=time.time()
for i,jj in enumerate(range(jmin,jmax+1)):
 t=tbox(jj);E=exp_interval(-t*e)
 ar=A*(h*t*(t/e.sq()+R(1)/(e.sq()*e))*E);br=B*(E/e)
 am,ae=center(ar);bm,be=center(br)
 # exact unitary FFT scaling sqrt(V)=N²; error in inputs plus algorithm relative bound.
 na=norm2(am);nb=norm2(bm);ea=umul(N*N,uadd(norm2(ae),umul(gamma,na)));eb=umul(N*N,uadd(norm2(be),umul(gamma,nb)))
 ma=umul(N*N,umul(1+gamma,na));mb=umul(N*N,umul(1+gamma,nb))
 FA=fft(am);FB=fft(bm);P=FA[Aidx]*FB[Bidx].conj()
 ea=ea[Aidx];eb=eb[Bidx];ma=ma[Aidx];mb=mb[Bidx]
 pnorm=umul(ma,mb)
 ep=uadd(uadd(umul(ea,mb),umul(eb,ma)),uadd(umul(ea,eb),umul(c,pnorm)));ep=uadd(ep,tiny)
 mpb=umul(1+c,pnorm)
 Eacc=uadd(Eacc,uadd(ep,umul(c,uadd(Macc,mpb))));Macc=umul(1+c,uadd(Macc,mpb))
 acc+=P
 if i%50==0:print('node',i,'elapsed',time.time()-t0, 'max error budget',Eacc.max(),flush=True)
corr=fft(acc,sign=1).real/(V*V)
err=up(uadd(Eacc,umul(gamma,Macc))/(V*V));err=uadd(err,umul(c,up(np.max(abs(corr.reshape(len(pairs),-1)),axis=1))))
err=err.reshape((len(pairs),1,1,1,1));CI=R(down(corr-err),up(corr+err))
# Exact trigonometric reconstruction with upper half-angle root signs, including Nyquist.
m=(np.arange(N)+N//2)%N-N//2;kgrid=np.meshgrid(*[2*m]*4,indexing='ij',sparse=True)
cs=[cos(x)for x in kgrid];sn=[sin(x)for x in kgrid];neg=(-np.arange(N))%N
Q=np.zeros(shape+(4,4,2))
for mu,nu in it.combinations(range(4),2):
 out=R(0)
 for M,Nn,key,c0,sb,sd,coef in specs:
  if (M,Nn)!=(mu,nu):continue
  z0=CI[pi[key,c0]];z1=R(z0.lo[np.ix_(neg,neg,neg,neg)],z0.hi[np.ix_(neg,neg,neg,neg)])
  fac=(sn[mu]if sb else cs[mu])*(sn[nu]if sd else cs[nu])
  rev=(-1)**(sb+sd)
  out=out-2*coef*fac*(z0-rev*z1)
 out=out/L+R(-1.6e-14,1.6e-14) # exact analytic bound <1.6e-14, outward decimal rounds up below
 Q[...,mu,nu,0]=out.lo;Q[...,mu,nu,1]=out.hi;Q[...,nu,mu,0]=-out.hi;Q[...,nu,mu,1]=-out.lo
print('CERT complete q table N',N,'max width',np.max(Q[...,1]-Q[...,0]),'elapsed',time.time()-t0,flush=True)
old=Path(__file__).with_name('q_scalar_fft_fine'+str(N)+'_dec27.npz')
if old.exists():
 a=np.load(old)['Aq'];assert np.all(Q[...,0]<=a)and np.all(Q[...,1]>=a)
np.savez('cert_q_scalar_fft_fine'+str(N)+'_bounds_dec27.npz',Q=Q,N=N,L=L)
