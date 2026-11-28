import sys
from pathlib import Path
exec(Path('e07_angle_den_ports.py').read_text().split('# At one native')[0])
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
Path(f'e07_angle_num_ports_{case}.json').write_text(json.dumps(dict(raw_X=list(map(str,x)),raw_Y=list(map(str,y)),v0=str(v0),vL=str(vL),vR=str(vR)),indent=2))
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
def actual_angle(nd,z):
 qw=nd[q]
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
from scipy.special import ive
# Original actual affected ten plaquettes. q and e read the same single marked plane;
# its value is fixed exactly, therefore excluded.
Fwords=[]
for xx in product(range(6),repeat=4):
 for aa in range(4):
  for bb in range(aa+1,4):
   v=site(xx); ya=tuple(geo[0][geo[1][v,aa]]);yb=tuple(geo[0][geo[1][v,bb]])
   w=[(xx,aa),(ya,bb),(yb,aa),(xx,bb)]
   if q in w and e in w:
    assert w==[q,c,e,b]
   elif q in w or e in w:Fwords.append(w)
assert len(Fwords)==10
# Nonflat frozen 9-coordinate node uses the identical actual p/r and w across all 6 bases.
nd={ed:A.quat(j%3+1,F(j+1,37))for j,ed in enumerate(active)}
W0=nd[q]
basef=lambda a: uu[site(a[0]),a[1]]
coef=[]
for z in [I,np.array([0.,0.,1.,0.])]:
 w=0.
 for ww in Fwords:
  x=I.copy()
  for j,ed in enumerate(ww):
   h=z if ed==e else qmul(W0,z) if ed==q else nd[ed] if ed in nd else basef(ed)
   if j>=2:h=h*np.array([1,-1,-1,-1])
   x=qmul(x,h)
  w+=8*x[0]
 coef.append(w)
alpha,beta=coef;rho=np.hypot(alpha,beta);phase=np.arctan2(beta,alpha)
zth=lambda t:np.array([np.cos(t),0.,np.sin(t),0.])
def val(th):
 g,ll=actual_angle(nd,zth(th)); P=np.exp(ll)
 return np.array([g*P,P])
n=9; sample=np.array([val(np.pi*i/n)for i in range(n)])
co=np.fft.fft(sample,axis=0)/n
js=np.r_[np.arange(5),np.arange(-4,0)]*2
recon=lambda th:np.einsum('k,ki->i',np.exp(1j*js*th),co,optimize=False).real
ctrl=max(np.max(np.abs(recon(th)-val(th)))for th in np.linspace(0,2*np.pi,23))
assert ctrl<2e-13
coeff=ive(abs(js),rho)/ive(0,rho)*np.exp(1j*js*phase)
out=np.einsum('k,ki->i',coeff,co,optimize=False).real
wr=2*np.pi*np.arange(128)/128
ww=np.exp(alpha*np.cos(wr)+beta*np.sin(wr)-rho)
xc=np.sum(np.array([recon(tt)for tt in wr])*ww[:,None],axis=0)/np.sum(ww)
assert np.max(np.abs(xc-out))<1e-13
print('WHOLE-ANGLE',case,'alpha beta',alpha,beta,'raw P-normalized signed cofactor and density, ratio',out,out[0]/out[1],'max recon error',ctrl,flush=True)
print('FOURIER8',case,co[:,0],flush=True)
Path(f'e07_whole_angle_{case}.json').write_text(json.dumps(dict(case=case,coeff_ell=coef,nine_coeff=[[list(map(float,z.real)),list(map(float,z.imag))]for z in co],harmonic=list(map(int,js)),scalar_raw=float(out[0]),density=float(out[1]),point_conditional_ratio_before_H=float(out[0]/out[1]),max_recon_error=float(ctrl)),indent=2))
# Full ten-link unified verification (original active 9 and separate exterior e).
Zi=pairs(active+[e])
assert len(set(Zi))==20
L10=block_diag(L,*[bas(PP[h])for h in (0,1)])
R10=block_diag(R,*[bas(PP[h])for h in (1,0)])
U10=R10.conj().T
Z10=mm(mm(U10,get(Zi,Zi)),L10)
upperZ=up(Z10)
assert upperZ<.15,(case,upperZ)
F0Y=src(nd[p],nd[r]); LL10=mm(F0Y[:,ids(Zi)],L10)
R10S=mm(mm(U10,get(Zi,[o])),S)
BB=mm(F0Y[:,srci],S)
assert np.linalg.norm(LL10)<.55 and np.linalg.norm(R10S)<.0004
native=[]
for i in range(9):
 z=zth(np.pi*i/9)
 n10={**nd,q:qmul(nd[q],z),e:z}
 W10=block_diag(*[Ea(a0,I,n10[(x,a0)])for x,a0 in active+[e]])
 Uc=mm(mm(L10.conj().T,W10),R10)
 assert np.max(abs(mm(mm(L10,Uc),U10)-W10))<3e-15 and np.linalg.norm(Uc,ord=2)<2.000000000001
 J=np.eye(120)+mm(Uc,Z10); KR=mm(Uc,R10S)
 w=np.linalg.solve(J,KR)
 assert np.linalg.norm(mm(J,w)-KR)<2e-16 and np.linalg.norm(w)<.0007
 v=BB-mm(LL10,w); cc0=np.trace(mm(A.G[0],v)).real; ff=np.exp(lp(J))
 assert abs(cc0)<1e-6 and .5<ff<1.
 native.append([cc0*ff,ff])
assert np.max(abs(np.array(native)-sample))<2e-13
print('UNIFIED-CERT',case,'projected120 upper',upperZ,'Y bound bound/R',np.linalg.norm(LL10),np.linalg.norm(R10S),flush=True)
p0=Path(f'e07_whole_angle_{case}.json'); j0=json.loads(p0.read_text())
j0.update(admitted_direct_points=np.array(native).tolist(),unified_projected_upper=upperZ)
p0.write_text(json.dumps(j0,indent=2))
ff=uu.copy()
for z0 in (p,r):ff[site(z0[0]),z0[1]]=nd[z0]
fc,_=curvature(ff,geo)
Ls=[]
for a0,b0 in zip(srcxx,yy):
 LL=np.einsum('xpi,pab,bc->xaic',fc[b0]-fc[a0],A.B,A.G[0]).transpose(1,0,3,2).reshape(4,-1)
 Ls.append(np.linalg.norm(LL))
assert sum(Ls)<12
j0.update(Y_numerical_Frob_bound=sum(Ls),rhssource_Frobenius=float(np.linalg.norm(R10S)),left_source_Frob=float(np.linalg.norm(LL10)))
p0.write_text(json.dumps(j0,indent=2))
print('native fixed read source actual sparse Y bound',sum(Ls),'literal D4 norms',Ls)
# Same-law inter-exterior scale. Removing local t5 defect from its actual
# authenticated H gives actual base Pf relative the common (time-shift)
# homogeneous-sheet Pf. H has verified native residual unlike an unchecked
# raw determinant at a changed seam.
phi_log=-lp(np.eye(24)-mm(ef,get(fi,fi)))
loss=0.
for xx in product(range(6),repeat=4):
 v=site(xx)
 for aa in range(4):
  for bb in range(aa+1,4):
   ya=tuple(geo[0][geo[1][v,aa]]);yb=tuple(geo[0][geo[1][v,bb]])
   w=[(xx,aa),(ya,bb),(yb,aa),(xx,bb)]
   if w in Fwords:continue
   x=I.copy()
   for j,ed in enumerate(w):
    u=nd[ed]if ed in nd else basef(ed)
    if j>=2:u=u*np.array([1,-1,-1,-1])
    x=qmul(x,u)
   loss+=8*(x[0]-1)
# Other 7766 literal factors plus −8 each for the 10 angular factors.
theta_weight=ive(0,rho)*np.exp(phi_log+loss-80+rho)
assert theta_weight>0.
j0.update(phi_log=phi_log,inactive_and_fixed_active_Wilson_log=loss,theta_common_raw_weight=theta_weight)
p0.write_text(json.dumps(j0,indent=2))
print('same physical whole-angle absolute scale given common homogeneous Pf:',theta_weight,'phi log',phi_log,'fixed all other Wilson log',loss)
