from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Fr
from math import factorial
import os,sys,json,time,numpy as np
base_script=Path(sys.argv[1]); s=base_script.read_text()
assert sha256(base_script.read_bytes()).hexdigest()==os.environ['PIN_SOLVER']
legacy=sys.argv[2];sys.argv=[str(base_script),legacy]
exec(s.split('full_entry_res=value(p,q,validate=True)[2]')[0])
# Verify the entire free response to four endpoints and the point source over exact integer dyadics.
ALL=block(list(range(V)),ep+[source])
scale=2**50
ir=np.rint(scale*ALL.real).astype(np.int64).reshape(V,4,3,60);ii=np.rint(scale*ALL.imag).astype(np.int64).reshape(V,4,3,60)
assert max(np.max(abs(ir)),np.max(abs(ii)))<2**52
rr=8*ir;ri=8*ii
for a in range(4):
 for k,nei in enumerate((fw[:,a],bw[:,a])):
  sg=np.ones(V,dtype=np.int64);sg[(coord[:,0]==(5 if k==0 else 0))&(a==0)]=-1
  proj=2*PROJECTORS[2*a+k]; ar=proj.real.astype(np.int64);ai=proj.imag.astype(np.int64)
  assert np.array_equal(proj,ar+1j*ai)
  r=ir[nei]*sg[:,None,None,None];i=ii[nei]*sg[:,None,None,None]
  rr-=np.einsum('st,xtic->xsic',ar,r)-np.einsum('st,xtic->xsic',ai,i)
  ri-=np.einsum('st,xtic->xsic',ar,i)+np.einsum('st,xtic->xsic',ai,r)
for j,x in enumerate(ep+[source]):
 rr[x,:,:,12*j:12*(j+1)]-=2*scale*np.eye(12,dtype=np.int64).reshape(4,3,12)
mx_i=int(max(abs(rr).max(),abs(ri).max()))
assert Fr(2*1400*mx_i,2*scale)<Fr(1,10**11)
EX=(ir+1j*ii).reshape(12*V,60)/scale
def sub(sites,which):
 rows=[12*x+j for x in sites for j in range(12)]
 return EX[rows,which]
GG=sub(ep,slice(0,48));gES=sub(ep,slice(48,60));gDE=sub(dst,slice(0,48));gDS=sub(dst,slice(48,60))
assert 4*sum(Fr(float(t))**2 for t in rowcoef.ravel())<16
def at(x,k):return sum((-1)**n*x**(2*n+1)/Fr(2*n+1) for n in range(k))
piL=16*at(Fr(1,5),20)-4*at(Fr(1,239),21)
piU=16*at(Fr(1,5),21)-4*at(Fr(1,239),20)
def cs_series(x,k):return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(k))
def cheb_verified(n):
 x,w=uquad_build(n)
 for j,(a,b) in enumerate(zip(x,w),1):
  lo,hi=cs_series(piU*j/(n+1),24),cs_series(piL*j/(n+1),25)
  z=Fr(float(a));wb=Fr(float(b));rad=Fr(1,10**14)
  assert z-rad<lo<=hi<z+rad and max(abs(lo),abs(hi))<Fr(999,1000)
  lo2=(max(Fr(0),lo,-hi))**2;hi2=max(lo*lo,hi*hi)
  a1=2*(1-hi2)/(n+1);b1=2*(1-lo2)/(n+1)
  assert wb*(1-Fr(1,10**6))<a1<=b1<wb*(1+Fr(1,10**6))
 return x,w
def uquad_build(n):
 k=np.arange(1,n+1)*np.pi/(n+1)
 return np.cos(k),2*np.sin(k)**2/(n+1)
def leg_p(n,x):
 a,b=Fr(1),x
 for k in range(1,n):a,b=b,((2*k+1)*x*b-k*a)/(k+1)
 return a,b
def leg_verify(n):
 x,w=leggauss(n);w=w/2
 rad=Fr(1,2**44); last=Fr(-1)
 for a,b in zip(x,w):
  z=Fr(float(a));wb=Fr(float(b));lo,hi=z-rad,z+rad
  assert last<lo<hi<1 and leg_p(n,lo)[1]*leg_p(n,hi)[1]<0 and max(abs(lo),abs(hi))<Fr(999,1000)
  last=hi
  p,q=leg_p(n,z);d=abs(n*(p-z*q)/(1-z*z)); dr=n**4*rad
  assert d>dr
  l2=(max(Fr(0),lo,-hi))**2;h2=max(lo*lo,hi*hi)
  a1=1/((1-l2)*(d+dr)**2);b1=1/((1-h2)*(d-dr)**2)
  assert wb*(1-Fr(1,10**6))<a1<=b1<wb*(1+Fr(1,10**6))
 return x,w
ca,wa=cheb_verified(55);cbx,wb=cheb_verified(62);cw,ww=leg_verify(26)
def expneg(x):
 z=-x/256
 assert 0<=z<=1
 term=v=1.
 for i in range(1,17):term=term*(z/i);v+=term
 v=1/v
 for i in range(8):v*=v
 return v
def mat(A,B):return np.einsum('ij,jk->ik',A,B,optimize=False)
stat=[0.,0.,0.,0.,0.] # max M, U, solve residual, Z_F, LU residual
Nhat=Zhat=Ahat=0.;started=time.monotonic()
for u,wu in zip(ca,wa):
 q0=np.array([u,0.,0.,np.sqrt(1-u*u)])
 for v,wv in zip(cbx,wb):
  f=np.sqrt(1-v*v)
  for w,ws in zip(cw,ww):
   r0=np.array([v,f*np.sqrt(1-w*w),0.,f*w])
   E=np.zeros((48,48),complex)
   for i,R in enumerate(wg.adjoint(np.stack((q0,r0)))):
    k=i*24;a,b=slice(k,k+12),slice(k+12,k+24)
    dR=R-np.eye(3);E[a,b]=-np.kron(Pminus,dR);E[b,a]=-np.kron(Pplus,dR.T)
   M=np.eye(48)+mat(GG,E)
   fct,piv=lu_factor(M,check_finite=True);zg=lu_solve((fct,piv),gES,check_finite=True)
   L=np.tril(fct,-1)+np.eye(48);U=np.triu(fct);perm=np.arange(48)
   for i,k in enumerate(piv):perm[i],perm[k]=perm[k],perm[i]
   assert np.max(np.abs(L))<2
   checks=(np.max(np.abs(M)),np.max(np.abs(U)),np.max(np.abs(mat(M,zg)-gES)),np.sqrt(np.sum(np.abs(zg)**2)),np.max(np.abs(M[perm]-mat(L,U))))
   stat=[max(a,float(b)) for a,b in zip(stat,checks)]
   assert stat[0]<5 and stat[1]<10 and stat[2]<1e-12 and stat[3]<1.999 and stat[4]<1e-12
   dd=np.diag(U);mod=np.sqrt(dd.real**2+dd.imag**2)
   assert np.min(mod)>.01 and np.max(mod)<10
   ph=np.sqrt(np.prod(mod))
   G=(gDS-mat(gDE,mat(E,zg))).reshape(len(dst),4,3,4,3)
   l=np.einsum('xab,i->xaib',cb,r0[1:]);rr=np.einsum('ab,i->iab',cs,q0[1:])
   at=np.einsum('xaib,xbidj->adj',l,G,optimize=False)
   c0=-np.einsum('adj,jdb->ab',at,rr); O=float(np.einsum('ab,ba->',GAMMA[0],c0).real)
   wt=wu*wv*ws*expneg(8*(3*u+5*v+np.sum(q0*r0)-9))*ph
   Zhat+=wt;Nhat+=wt*O;Ahat+=abs(wt*O)
# Strict lower/upper bounds on the float transcript; the analytical layer budgets are independently checked.
assert 1.09e-5<Zhat<1.10e-5 and 7.2e-9<Nhat<7.3e-9 and Ahat<1e-6
print(json.dumps(dict(status='ENCLOSURE_INPUT_NUMERIC_PASS',integer_residual_max_units=mx_i,port_free_error_2norm='1e-11',guard_max_M_U_reduced_resid_Zfro_LUresid=stat,Z_hat=Zhat,M_hat=Nhat,M_absolute_sum=Ahat,nodes=55*62*26,seconds=round(time.monotonic()-started,3)),indent=2))
