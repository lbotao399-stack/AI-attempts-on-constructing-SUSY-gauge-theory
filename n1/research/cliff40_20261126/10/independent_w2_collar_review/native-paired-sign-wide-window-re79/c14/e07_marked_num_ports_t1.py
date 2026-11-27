import sys
from pathlib import Path
exec(Path('e07_marked_den_coupling_t1.py').read_text().split('# At one native')[0])
from wilson_gauge import curvature
fr=ns
ro,F0=fr['exact_tables'](0,geo)
U=np.zeros((6,4,4));U[:,:,0]=1; U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps);U[case,1]=A.quat(1,-eps)
uu=U[ts].copy(); uu[fi[0],1]=A.quat(1,-eps)
p=((2,0,0,0),3);r=((4,3,0,0),3)
S=np.einsum('pi,pab->iab',F0[0,3:],A.B[3:]).transpose(1,0,2).reshape(12,4)
assert np.linalg.norm(S)<.001
G0h=H.reshape(1296,4,3,len(didx))
srcxx=[np.flatnonzero(ts==j) for j in (2,3)]; yy=[geo[1][x,0]for x in srcxx]
def src(pv,rv):
 f=uu.copy();f[site(p[0]),p[1]]=pv;f[site(r[0]),r[1]]=rv
 ff,_=curvature(f,geo)
 assert np.max(np.abs(ff[0]-F0[0]))<1e-13
 yy0=[]
 for t,z in zip(srcxx,yy):
  d=ff[z]-ff[t]
  LL=np.einsum('xpi,pab,bc->xaic',d,A.B,A.G[0]).transpose(1,0,3,2).reshape(4,-1)
  GG=(G0h[z]-G0h[t]).reshape(-1,len(didx))
  yy0.append(mm(LL,GG))
 return -(yy0[0]-yy0[1])/2
ids=lambda s:[list(didx).index(z) for z in flat(s)]
D=np.eye(4)
pav=(src(D[0],D[0])+src(-D[0],D[0]))/2
pder=np.stack([src(z,D[0])-pav for z in D])
cen=(src(D[0],D[0])+src(D[0],-D[0]))/2-(src(D[0],D[0])-pav)
rder=np.stack([src(D[0],z)-(src(D[0],D[0])-pav)-cen for z in D])
assert np.max(np.abs(src(np.ones(4)/2,np.ones(4)/2)-cen-np.sum(pder+rder,axis=0)/2))<1e-13
o=site((0,0,0,0)); srci=ids([o])
op=lambda x:np.linalg.norm(x)
def max_affine(fn):
 cent=op(fn(cen))
 pnorm=np.sqrt(sum(op(fn(z))**2 for z in pder))
 rnorm=np.sqrt(sum(op(fn(z))**2 for z in rder))
 return float(cent+pnorm+rnorm)+2e-7
raw=[max_affine(lambda z:z[:,srci]),max_affine(lambda z:z[:,ids(Pi)]),max_affine(lambda z:mm(z[:,ids(Ai)],L))]
# Response arms to a common *true* source S, at each all-active base law.
# .001 or smaller from same native analytic clover, not sampled.
GS0=get(Pi,[o]); GS1=mm(Rt,get(Ai,[o]))
ds=[op(mm(GS0,S)),op(mm(GS1,S))]
s_pad=F('2e-9')
x=[F(int(np.ceil(v*10**9)),10**9)for v in raw]
y=[F(int(np.ceil(v*10**9)),10**9)+s_pad for v in ds]
Ainv=F(2)/(1-2*F('.044'))
c1=F('.254');c2=F('.280')
# bound source outputs after arbitrary true all-nine active nonlinear E.
v0=x[0]*F('.001')+x[2]*Ainv*y[1]
vL=x[1]+x[2]*Ainv*c2
vR=y[0]+c1*Ainv*y[1]
print('actual source anchor AF maps G0 origin,P,L',list(map(float,x)),'G0 S P and projected A',list(map(float,y)))
print('all-nine absolute source g, YP, PGS bounds',float(v0),float(vL),float(vR))
Path('e07_marked_num_ports_t1.json').write_text(json.dumps(dict(raw_X=list(map(str,x)),raw_Y=list(map(str,y)),v0=str(v0),vL=str(vL),vR=str(vR)),indent=2))
direct=set(decode(ports['exterior_B0_magnetic_legs']))|set(decode(ports['exterior_D4_time2_3_temporal_transports']))
assert e not in direct and q not in direct
# D4 clover read sites span times2,3,4, so neither wrap link is a clover leg.
assert all(a0 in (2,3,4) for a0 in set(ts[np.concatenate(srcxx+yy)]))
def qmul(x,z):return np.r_[x[0]*z[0]-np.dot(x[1:],z[1:]),x[0]*z[1:]+z[0]*x[1:]+np.cross(x[1:],z[1:])]
def Ea(a,x,z): return (-1 if a==0 else 1)*E(a,A.adjoint(z)-A.adjoint(x))
def lp(M):
 xx,rr=np.linalg.qr(M)
 assert np.max(np.abs(mm(xx,rr)-M))<1e-13 and all(np.abs(np.diag(rr))>.5)
 return np.sum(np.log(np.abs(np.diag(rr))))/2
def actual(nd,t):
 z=A.quat(2,F(str(t)));qw=nd[q]
 PP0=src(nd[p],nd[r])
 abc=block_diag(*[Ea(a,I,nd[(x,a)])for x,a in active]); ah=mm(mm(Lt,abc),R)
 KK=np.eye(108)+mm(ah,short)
 Aleft=mm(PP0[:,ids(Ai)],L)
 def correction(right):
  return np.linalg.solve(KK,mm(ah,mm(Rt,get(Ai,right))))
 RP=correction(Pi); RO=correction([o])
 GP=get(Pi,Pi)-mm(mm(get(Pi,Ai),L),RP)
 YP=PP0[:,ids(Pi)]-mm(Aleft,RP)
 GO=get(Pi,[o])-mm(mm(get(Pi,Ai),L),RO)
 Y0=PP0[:,srci]-mm(Aleft,RO)
 K=block_diag(Ea(0,qw,qmul(qw,z)),Ea(0,I,z))
 J=np.eye(48)+mm(K,GP)
 Y=Y0-mm(YP,np.linalg.solve(J,mm(K,GO)))
 gg=np.trace(mm(mm(A.G[0],Y),S)).real
 return gg,lp(KK)+lp(J)
nd={edge:A.quat(i%3+1,F(i+1,37))for i,edge in enumerate(active)}
col=np.array([1.,1.,-1.,-1.]);nr={ed:q0*col for ed,q0 in nd.items()}
for tau in [0.,.001,-.001,.00002,-.00002]:
 x=actual(nd,tau); y=actual(nr,-tau)
 assert max(abs(a-b)for a,b in zip(x,y))<1e-13
 assert abs(x[0])<float(v0)+.004*abs(tau)
 print('true nonflat source, reflected Pf/cofactor node check',tau,x,y)
assert abs(actual(nd,.001)[0]-actual(nd,-.001)[0])>1e-13
