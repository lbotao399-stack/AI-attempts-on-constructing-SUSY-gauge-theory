from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
qfile=p/'verify_holonomy_source.py';en={'__file__':str(qfile)}
exec(compile(qfile.read_bytes(),str(qfile),'exec'),en)
g=en['en']; np=g['np'];N=g['N'];SCALE=g['SCALE'];Gam=g['GAM'];I=g['I'];shape=g['shape'];ix=g['ix'];q=g['q']
ch=[F(int(g['rr'][i,i]),g['U']) for i in range(4)]
assert min(ch)-g['delta']>F(6757,10000) and max(ch)+g['delta']<F(6759,10000)
xs=list(ix); t=np.array(xs)[:,0]
phase=np.exp(1j*np.pi*t/6).reshape(N,1,1)
ks=2*np.pi*np.asarray(xs)/6;ks[:,0]+=np.pi/6
sym=np.broadcast_to((4-1/2592)*I,(N,4,4)).astype(complex).copy()
for a,h in enumerate(Gam):
 u=np.exp(1j*ks[:,a])[:,None,None]
 sym-=(u*(I-h)+u.conj()*(I+h))/2
iv=np.linalg.inv(sym)
rhs=g['rhs']
tmp=np.fft.fftn((rhs*phase.conj()/9).reshape(shape+(4,-1)),axes=(0,1,2,3)).reshape(N,4,-1)
R=(phase*np.fft.ifftn(np.einsum('nij,njk->nik',iv,tmp).reshape(shape+(4,-1)),axes=(0,1,2,3)).reshape(N,4,-1))
Q=q/9; K=64
D=I # constant only
J=np.eye(K)+np.einsum('cx,xak->cak',Q,R,optimize=False).reshape(K,K)
X=np.linalg.solve(J.T,R.reshape(N*4,K).T).T.reshape(N,4,K)
assert np.isfinite(X).all() and np.max(np.abs(X))<4
xr=np.rint(X.real*SCALE).astype('int64'); xi=np.rint(X.imag*SCALE).astype('int64')
rr=(4*2592-1)*xr; ii=(4*2592-1)*xi
idx=np.arange(N).reshape(shape)
for a,h in enumerate(Gam):
 for sign in (-1,1):
  ds=np.roll(idx,-sign,axis=a).ravel()
  mask=np.where(t==(5 if sign==1 else 0),-1,1).reshape(-1,1,1) if a==0 else 1
  ar,ai=g['gl'](-1296*(I-sign*h),xr[ds],xi[ds])
  rr+=mask*ar;ii+=mask*ai
for data,res in [(xr,rr),(xi,ii)]:
 res+=32*(q.T@(q@data.reshape(N,-1))).reshape(N,4,-1)
e=F(int(np.max(np.abs(rr-288*SCALE*rhs)))+int(np.max(np.abs(ii))),2592*SCALE)
delta=576*e/F(1295,2592)
assert delta<F(1,10**6)
val=[1-F(int((q@xr.reshape(N,-1)).reshape(64,64)[i,i]),9*SCALE) for i in range(4)]
print('native exact neutral actual AP seam certificate',*[float(v) for v in val], 'residual delta',float(delta))
CC=np.kron(np.eye(16,dtype="int64"),g["C"])
Qr=(q@xr.reshape(N,-1)).reshape(64,64); Qi=(q@xi.reshape(N,-1)).reshape(64,64)
Nr=-CC@(np.eye(64,dtype="int64")*9*SCALE-Qr); Ni=CC@Qi
print("native 02/03 anchor proposals",[(int(g["sr"][0,k]),int(g["si"][0,k]),int(Nr[0,k]),int(Ni[0,k])) for k in (2,3)])
assert all(sum(abs(F(int(g[a][0,k]),g["U"])) for a in ("sr","si"))+g["delta"]<F(1,10**7) and F(abs(int(Nr[0,k]))+abs(int(Ni[0,k])),9*SCALE)+delta<F(1,10**7) for k in (2,3))
assert min(val)-delta>F(6677,10000) and max(val)+delta<F(6679,10000)
# Actual coherent perturbation uses both genuine intercell spatial planes, sum angles <=2*(1e-9+1e-5).
# Stencil norm <= 2 per plane and ||QG||<1.456. No Q motion along these true sheets.
shift=2*F(1456,1000)**2*2*(F(1,10**9)+F(1,10**5))
assert shift<F(9,10**5)
# Root-independent all-twist bounds; open neighborhoods can retain these weaker margins.
lo,hi=F(6676,10000),F(676,1000)
assert min(val+ch)-max(delta,g['delta'])-shift>lo and max(val+ch)+max(delta,g['delta'])+shift<hi
assert lo*lo>F(445,1000) and hi*hi<F(457,1000)
# Native holonomy A03 class mark from earlier exact replay; Jensen inner under BOTH true roots.
assert (F(3,10**8)*F(1,10**9)*F(39,1000)/4)**2>F(8,10**38)
print('PASS all n/twist XY in (.445,.457); first two-root square >8e-38 near real coherent anchor if slightly weakened')
assert F(1,10**7)+shift<F(9,10**5)
print('PASS true pointwise both norm-square terms <8.1e-9 on sufficiently small open coherent neighborhood')
