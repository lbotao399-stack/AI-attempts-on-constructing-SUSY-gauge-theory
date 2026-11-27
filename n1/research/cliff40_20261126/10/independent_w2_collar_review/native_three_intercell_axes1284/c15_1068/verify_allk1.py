from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from hashlib import sha256
from math import isqrt
import json,numpy as np
d=Path(__file__).resolve().parent
def sh(x,k):return tuple((u+(j==k))%6 for j,u in enumerate(x))
sites=list(product(range(6),repeat=4))
ss=[(0,0,0)]+[tuple(t%6 if a==j else 0 for a in range(3)) for j in range(3) for t in (-1,1)]
star={((1,)+v,0) for v in ss}
sv={x for a,k in star for x in (a,sh(a,k))}
pp=[{(x,a),(x,b),(sh(x,a),b),(sh(x,b),a)} for x in sites for a,b in combinations(range(4),2)]
bad=set.union(*(x for x in pp if x&star))
prev={(tuple(x),j) for role in json.loads((d/'c15_forest_588_roles.json').read_text()) for x,j in role}
eset={y for x,j in prev for y in (x,sh(x,j))}
# All x1 intercell links on AP-seam time layers, disjoint; pick first 32 per time.
extra=sorted([(x,1) for x in sites if x[1] in (1,4) and (x,1) not in prev|bad]) 

assert len({y for x,j in extra for y in (x,sh(x,j))})==2*len(extra)
print('complete axis1 all-time release',len(extra),flush=True)
assert all({x,sh(x,j)}&eset and not {x,sh(x,j)}&sv for x,j in extra)
assert len(extra)==264 and len(prev|set(extra))==852
all_axis={(x,1) for x in sites if x[1] in (1,4)}
assert len(all_axis)==432
blocked=all_axis-(prev|set(extra))
assert blocked<=bad
print('axis1 true full class, star-incompatible, old within class',len(all_axis),len(blocked),len(all_axis&prev),flush=True)
assert all(not(p&star and p&(prev|set(extra))) for p in pp)
n=len(extra); k=4*(14+2*n)
ans=[F(0)]*7
for name,pin,c in (
('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238',2),
('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3',1)):
 src=(d/name).read_bytes();assert sha256(src).hexdigest()==pin; src=src.decode()
 src=src.replace('inds=[ix[(t,)+x] for t in (1,2) for x in sites]','inds=[ix[(t,)+x] for t in (1,2) for x in sites]+[ix[x] for x,j in extra]+[ix[hop(x,j)] for x,j in extra]')
 src=src.replace('N,4,56',f'N,4,{k}').replace('error*72*8','error*72*69')
 oldline='X=Y-(R.reshape(N*4,C*4)@np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1))).reshape(Y.shape)'
 assert oldline in src
 src=src.replace(oldline,'X=Y-np.einsum("ik,kj->ij",R.reshape(N*4,C*4),np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1)),optimize=False).reshape(Y.shape)\nassert np.isfinite(X).all()')
 src=src[:src.index('# Exact integer Gram trace bound')]
 with np.errstate(all='raise'):
  env={'extra':extra,'hop':sh};exec(compile(src,name,'exec'),env)
 E=env['mat_err']; S=env['scale']; I,g=env['I'],env['gam']
 U=env['XR'][env['inds']].reshape(k,k); V=env['XI'][env['inds']].reshape(k,k)
 def z(A):return np.asarray(A.real,dtype='int64'),np.asarray(A.imag,dtype='int64')
 A=U[56:,:56].copy();B=V[56:,:56].copy()
 for i in range(2*n):
  a,b=z(I+(1 if i<n else -1)*g[1]);r=slice(4*i,4*i+4)
  u,v=A[r,:].copy(),B[r,:].copy(); A[r,:]=a@u-b@v;B[r,:]=a@v+b@u
 for i in range(14):
  a,b=z(I-(1 if i<7 else -1)*g[0]);r=slice(4*i,4*i+4)
  u,v=A[:,r].copy(),B[:,r].copy(); A[:,r]=u@a-v@b;B[:,r]=u@b+v@a
 for j in range(7):
  rows=list(range(4*j,4*j+4))+list(range(4*(j+7),4*(j+8)))
  v=F(sum(int(y)**2 for X in (A,B) for y in X[:,rows].ravel()),16*S*S)
  assert v<F(1,10)
  ans[j]+=c*(v+(F(2,3)+3*E)*3*E)
print('native extra projected squared Frobenius upper',*[float(x) for x in ans],flush=True)
print('all actual overlapping endpoints:',len(eset&{y for x,j in extra for y in (x,sh(x,j))}),flush=True)
assert max(ans)<F(432,10000)
# Re-certify all B0 rows/columns and the physical L gap using the old native proof.
ssrc=d/'verify_c15_forest_588_native_q.py'
ssb=ssrc.read_bytes()
assert sha256(ssb).hexdigest()=='bc89ee8bfbf167e3eb2b97edcafe8148f5d13a6205cc72cf577c7fea989b3153'
s=ssb.decode().split('a=F(177,100)')[0]
en={'__file__':str(ssrc)};exec(compile(s,str(ssrc),'exec'),en)
Q,dn,up,cos_i,exp_int,sq=(en[k] for k in ('Q','dn','up','cos_i','exp_int','sq'))
a=F(88,25);F0=F(156,1000);F1=F(432,10000); Nphys=F(2592,1295)
assert F(1,5)+2*(F0+F1)+4*Nphys*(sq(F0)+sq(F1))**2<a
eps=F(1,10**8)
assert 4*6**4-1280-7-852==3045
assert F(255,1000)-F(255,1000)**3/6>F(1,4)+5*eps
N=Z=0
for j in range(280):
 cl,ch=F(cos_i(j+1)[0],Q),F(cos_i(j)[1],Q)
 assert 0<cl<ch<=1
 hh=F(j+1,400)
 if j<102: Z+=up(ch*ch*F(exp_int(up(48*(ch-1)+a*hh),True),Q))
 else: N+=dn(cl*cl*F(exp_int(dn(48*(cl-1)-a*hh),False),Q))
cf=F(N,N+Z)
ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
hi_one=1-cf/ratio
hi=1-(1-(1-cf)**6)/ratio
rs=[F(140,1000)]+[F(187,1000)]*6
rho=[F(1006,1000)*r+F(1,1000) for r in rs]
nom=F(345,1000)/F(exp_int(up(a*sum(sq(r)+F(286,1000)*r for r in rho)),True),Q)
t=F(16,10);w=a*(t+F(286,1000)); c=40-2*w
base=8*c/(c+8)*(1-F(3)/(2*(c-8)))
assert 5*base>2*w
mr=3/(6*base-2*w);ml=F(3)/(c-8)+F(128)/(c-8)**2*mr
den=F(exp_int(up(7*a/(4*t)+w*(mr+6*ml)),True),Q)
lo=nom/(den*ratio)
print('852 genuine overlap common law: leaf floor, lower, upper',float(cf),float(lo),float(hi_one),float(hi),flush=True)
assert lo>F(4,10**12) and hi_one<F(984,1000) and hi<F(905,1000)
print('PASS true common native 852 endpoint-overlap original spatial roster: 4e-12<p<.905')
