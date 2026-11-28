from pathlib import Path
sr=Path('e07_full_e_plus_r.py').read_text().split('# Genuine signed source variation')[0]
sn=Path('e07_full_e_native.py').read_text()
s1=sn.split("vv=[];ws=[];zs=[]")[0].replace('e07_full_e_den_ports.py','e07_hess_k_den_ports.py').replace('e07_full_e_num_ports_', 'e07_k_c2_setup_')
s2=sr.split('# Whole physical r=')[1]
exec(s1+chr(10)+'# Whole physical r='+s2)
pi=active.index(p); ps=spl[pi]; pp=site(p[0]); ri=active.index(r); rr=spl[ri]
assert pi==6 and ri==7
# Actual separate p Wilson staple = (6,0,0,0), and its 6 planes share no
# currently free e,r,q. Affine source sum is checked in all exact basis corners.
assert np.max(abs(staple(uu,geo[1],geo[2],np.array([pp]),3)[0]-[6,0,0,0]))<1e-15
for z in product(range(6),repeat=4):
 u0=site(z)
 for aa in range(4):
  for bb in range(aa+1,4):
   za=tuple(geo[0][geo[1][u0,aa]]);zb=tuple(geo[0][geo[1][u0,bb]])
   zz={(z,aa),(za,bb),(zb,aa),(z,bb)}
   if p in zz:assert not ((set(active+[e])-{p})&zz)
# Independent literal clover path check: no direct source term reads both.
ns0={}
exec(Path('e07_nine_outer_open_patch.py').read_text().split('# Scalar exact outward estimates.')[0],ns0)
cf=ns0['cl'] if 'cl' in ns0 else None
def four_cl(a0,b0):
 ct=((a0,1),(b0,1),(a0,-1),(b0,-1))
 return tuple(ct[j:]+ct[:j]for j in range(4))
for z in (x for x in product(range(6),repeat=4)if x[0] in (2,3,4)):
 for a0 in range(4):
  for b0 in range(a0+1,4):
   for c0 in four_cl(a0,b0):
    assert not {p,r}<=set(ns0['word'](z,c0))
can=src(I,I)
cs=np.r_[np.eye(4),-np.eye(4)]
for x in cs:
 for y in cs:
  d=src(x,y)-src(x,I)-src(I,y)+can
  assert np.max(np.abs(d))<1e-13
LP0=np.array([mm((src(z,I)-can)[:,ids(Zi)],L10) for z,_ in rn])
SP0=np.array([mm((src(z,I)-can)[:,srci],S)for z,_ in rn])
def port(z,i,a):
 s=spl[i]; t=slice(i*24,(i+1)*24)
 return mm(mm(LT10[s,t],Ea(a,I,z)),R10[t,s])
EP=np.array([port(z,pi,3)for z,_ in rn]); wp=np.array([w for _,w in rn])
GC=Z10[:,ps]; GR=Z10[ps,:]
Pframe=[port(z,ri,3)for z,_ in rn]; B0=mm(mm(U10,get(Zi,[o])),S)
LK=block_diag(*[bas(PP[6+h])for h in (0,1)])
RK=block_diag(*[bas(PP[6+h])for h in (1,0)])
RKT=RK.conj().T
ZAk=mm(mm(U10,get(Zi,Ki)),LK); ZkA=mm(mm(RKT,get(Ki,Zi)),L10)
Zkk=mm(mm(RKT,get(Ki,Ki)),LK); Bk0=mm(mm(RKT,get(Ki,[o])),S)
LPk=np.array([mm((src(z,I)-can)[:,ids(Ki)],LK) for z,_ in rn])
rhs=np.c_[B0,GC,ZAk]
# Exact derivatives of true spatial adjoint at I: R'_a=2[n_a]_x and R''_a=4[n_a]_x^2.
E1=[];E2=[]
for n in np.eye(3):
 C=np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]])
 E1.append(mm(mm(LK.conj().T,E(3,2*C)),RK))
 E2.append(mm(mm(LK.conj().T,E(3,4*mm(C,C))),RK))
assert max(np.linalg.norm(v,ord=2) for v in E1)<2.00000000001
xp=[]
for v in ys:
 if next(x for x in v if x!=0)>0:
  qside=np.r_[0.,v]
  xp.append(mm(mm(LK.conj().T,Ea(3,I,qside)),RK))
assert len(xp)==6
xp=np.array(xp)
from scipy.linalg.blas import zgemm
def logpf(M):
 U,K=np.linalg.qr(M)
 assert np.max(np.abs(zgemm(1.,U,K)-M))<1e-13 and np.min(np.abs(np.diag(K)))>.5
 return np.sum(np.log(np.abs(np.diag(K))))/2
mmB=lambda a,b:np.einsum('...ij,...jk->...ik',a,b,optimize=False)
Etmp=Econst.copy(); Etmp[ps,ps]=0
EJ=np.empty((120,28),complex); J=np.empty((120,120),complex)
JI=np.eye(120,dtype=complex); I12=np.eye(12,dtype=complex)
sumP=np.zeros(2); mQ=np.zeros(4); ncount=0; maxL=0.; maxbase=0.; maxQ=0.; maxPf=0.
rlog=[]; Ymax=0.; avgH=0.; maxH=0.; K_one=np.zeros(2); K_c1=np.zeros(2); K_c2=np.zeros(2); K_one_e=np.zeros(4);K_c1_e=np.zeros(4);K_c2_e=np.zeros(4); maxK1=0.;maxK2=0.
# Per-node native source row envelope: use affine sum + true sparse norms.
def yn(z0,z1):
 f=uu.copy();f[site(p[0]),3]=z0;f[site(r[0]),3]=z1
 cur,_=curvature(f,geo)
 ll=0.
 for x,y in zip(srcxx,yy):
  A0=np.einsum('xpi,pab,bc->xaic',cur[y]-cur[x],A.B,A.G[0])
  ll+=np.linalg.norm(A0)
 return float(ll)
yp=max(yn(z,I)for z,_ in rn); yc=yn(I,I); yr=max(yn(I,z)for z,_ in rn)
Ymax=yp+yc+yr
assert Ymax<13
for j,(zr,wr0) in enumerate(rn):
 F0Y=src(I,zr)
 yrow=LP0+mm(F0Y[:,ids(Zi)],L10)[None,:,:]
 bsrc=SP0+mm(F0Y[:,srci],S)[None,:,:]
 yk=LPk+mm(F0Y[:,ids(Ki)],LK)[None,:,:]
 eL=np.linalg.norm(yrow.reshape(36,-1),axis=1);e0=np.abs(np.einsum('ij,kji->k',A.G[0],bsrc,optimize=False).real)
 maxL=max(maxL,float(max(eL)));maxbase=max(maxbase,float(max(e0)))
 Etmp[rr,rr]=Pframe[j]; ssum=np.zeros((36,2))
 for idx,(we,cd) in enumerate(es):
  for k,v in cd.items():Etmp[spl[k],spl[k]]=v
  np.copyto(J,JI)
  for s in spl:
   J[s]+=mm(Etmp[s,s],Z10[s]); EJ[s]=mm(Etmp[s,s],rhs[s])
  X=np.linalg.solve(J,EJ)
  assert np.linalg.norm(zgemm(1.,J,X)-EJ)<3e-15 and np.linalg.norm(X[:,:4])<.0007
  XP=X[:,4:16]; XK=X[:,16:]
  L1=Z10[ps,ps]-mm(GR,XP); R1=B0[ps]-mm(GR,X[:,:4]); pk=ZAk[ps]-mm(GR,XK)
  kp=ZkA[:,ps]-mm(ZkA,XP); kk=Zkk-mm(ZkA,XK); bk=Bk0-mm(ZkA,X[:,:4])
  B=I12+mmB(EP,L1); V=mmB(EP,np.c_[R1,pk])
  Rv0=np.linalg.solve(B,V); Rv=Rv0[:,:,:4]; Xpk=Rv0[:,:,4:]
  kGym=kk-mmB(kp,Xpk); kBym=bk-mmB(kp,Rv)
  assert np.linalg.norm(mmB(B,Rv0)-V)<1e-15 and np.max(np.linalg.norm(Rv.reshape(36,-1),axis=1))<.0007
  A1=yrow[:,:,ps]-mmB(yrow,XP);Z1=bsrc-mmB(yrow,X[:,:4])-mmB(A1,Rv)
  g=np.einsum('ij,kji->k',A.G[0],Z1,optimize=False).real
  kAym=yk-mmB(yrow,XK)-mmB(A1,Xpk)
  kD,RD=np.linalg.qr(B)
  assert np.max(np.abs(mmB(kD,RD)-B))<1e-13
  f0=np.exp(logpf(J)); f1=np.exp(np.sum(np.log(np.abs(np.diagonal(RD,axis1=1,axis2=2))),axis=1)/2)
  f=f0*f1; assert min(f)>.5 and max(f)<1.1 and max(abs(g))<1e-5
  if (j,idx) in ((0,0),(11,23),(23,122),(35,274)):
   for k0 in (0,13,35):
    ee=Etmp.copy();ee[ps,ps]=EP[k0]
    JJ=JI+zgemm(1.,ee,Z10); ex0=zgemm(1.,ee,B0)
    ww0=np.linalg.solve(JJ,ex0)
    yy0=bsrc[k0]-zgemm(1.,yrow[k0],ww0)
    gg0=np.trace(mm(A.G[0],yy0)).real
    assert abs(gg0-g[k0])<1e-14 and abs(np.exp(logpf(JJ))-f[k0])<1e-13
   print('blind direct 120 full mixed native versus split verified',case,j,idx,flush=True)
   if len(sys.argv)>3 and sys.argv[3]=='control':raise SystemExit(0)
  # Native full raw Pf-cofactor second derivative along each of three
  # original color axes, yielding the unbiased S2-isotropic second coefficient.
  HH=np.zeros(36); PP1=np.zeros(36)
  for h1,h2 in zip(E1,E2):
   tmp=mmB(kGym,h1); pr=.5*np.trace(tmp,axis1=1,axis2=2)
   p2=.5*np.trace(mmB(kGym,h2)-mmB(tmp,tmp),axis1=1,axis2=2)
   g1=-np.einsum('ij,kji->k',A.G[0],mmB(mmB(kAym,h1),kBym),optimize=False)
   xx=2*mmB(h1,tmp)-h2
   g2=np.einsum('ij,kji->k',A.G[0],mmB(mmB(kAym,xx),kBym),optimize=False)
   z=(g2+2*pr*g1+(p2+pr*pr)*g)*f
   assert max(abs(z.imag))<1e-13
   HH+=z.real/6; PP1+=((p2+pr*pr)*f).real/6
  avgH+=wr0*we*np.dot(wp,HH); maxH=max(maxH,float(max(abs(HH))))
  # Seven radial observables unneeded: at s=1 k0=0 the actual even physical
  # quartic on S² is integrated by 6 antipodal reps exactly. Native rows
  # maintain joint e,p,r Wick and Pf, true e/r/p atomic weights.
  # Batch all six genuine directions. Use controlled no-pivot LU: J=I+M,
  # ||M||<.036, and every actual updated diagonal pivot independently >.9.
  allJ=I12+np.einsum('aij,bjk->abik',xp,kGym,optimize=False)
  rhsK=np.einsum('aij,bjl->abil',xp,kBym,optimize=False)
  JJ=allJ.copy(); dd=rhsK.copy()
  dlog=np.zeros((6,36))
  for h0 in range(12):
   piv=JJ[...,h0,h0]
   assert np.min(np.abs(piv))>.9
   dlog+=np.log(np.abs(piv))
   if h0<11:
    zeta=JJ[...,h0+1:,h0]/piv[...,None]
    JJ[...,h0+1:,h0+1:]-=zeta[...,None]*JJ[...,None,h0,h0+1:]
    dd[...,h0+1:,:]-=zeta[...,None]*dd[...,None,h0,:]
  for h0 in range(11,-1,-1):
   if h0<11:dd[...,h0,:]-=np.einsum('...i,...ij->...j',JJ[...,h0,h0+1:],dd[...,h0+1:,:],optimize=False)
   dd[...,h0,:]/=JJ[...,h0,h0,None]
  assert np.max(np.abs(mmB(allJ,dd)-rhsK))<1e-14
  pk=f[None,:]*np.exp(dlog/2)
  gk=g[None,:]-np.einsum('ij,akji->ak',A.G[0],np.einsum('kij,akjl->akil',kAym,dd,optimize=False),optimize=False).real
  if (j,idx) in ((0,0),(11,23),(23,122),(35,274)):
   for h0,p0 in ((0,0),(2,13),(5,35)):
    assert np.max(np.abs(np.linalg.solve(allJ[h0,p0],rhsK[h0,p0])-dd[h0,p0]))<1e-13
    assert abs(np.exp(logpf(allJ[h0,p0]))*f[p0]-pk[h0,p0])<1e-13
  rows1=np.stack(((pk*gk).mean(axis=0),pk.mean(axis=0)),axis=1)
  hh=np.stack((HH,PP1),axis=1)
  g0=np.stack((g*f,f),axis=1)
  tt=rows1-g0-hh
  z=zs[idx]; z1=np.einsum('i,ij->j',wp,rows1,optimize=False);hs=np.einsum('i,ij->j',wp,hh,optimize=False); ts=np.einsum('i,ij->j',wp,tt,optimize=False)
  af=wr0*we
  K_one+=af*z1;K_c1+=af*hs;K_c2+=af*ts
  K_one_e+=af*z1[0]*z;K_c1_e+=af*hs[0]*z;K_c2_e+=af*ts[0]*z
  maxK1=max(maxK1,float(np.max(np.abs(rows1[:,0]))));maxK2=max(maxK2,float(np.max(np.abs(tt[:,0]))))
  h=g*f; maxQ=max(maxQ,float(max(abs(h))));maxPf=max(maxPf,float(max(f)))
  ssum[:,0]+=we*h; ssum[:,1]+=we*f
  mQ+=wr0*we*np.dot(wp,h)*zs[idx]
  ncount+=36
 ssr=np.einsum('i,ij->j',wp,ssum,optimize=False)
 sumP+=wr0*ssr
 rlog.extend([float(wr0*w),float(a),float(b),float(ll),float(g0)]for w,(a,b),ll,g0 in zip(wp,ssum,eL,e0))
 if j%4==3:print('joint full p+r sectors',case,j+1,ncount,'P,Q',sumP,flush=True)
assert ncount==356400
odd=json.loads(Path(f'e07_full_e_plus_r_{case}.json').read_text())
h48=mp.mpf(odd['h48']); common=mp.mpf(odd['raw_common'])*h48/mp.exp(48*mp.mpf(str(nd[p][0]-1)))
res=dict(case=case,Q=str(sumP[0]),P=str(sumP[1]),Qe=mQ.tolist(),rows=rlog,Ymax=Ymax,maxL=maxL,Rnorm=float(np.linalg.norm(B0)),max_gbase=maxbase,maxQ=maxQ,maxP=maxPf,quiet_k_c1=str(float(avgH)),max_k_c1=maxH,raw_common=mp.nstr(common,52),count=ncount,quadrature_h48=odd['h48'])
res.update(K_QP_at_s1=K_one.tolist(),K_QP_c1=K_c1.tolist(),K_QP_c2=K_c2.tolist(),K_Qe_at_s1=K_one_e.tolist(),K_Qe_c1=K_c1_e.tolist(),K_Qe_c2=K_c2_e.tolist(),max_k_Q_s1=maxK1,max_k_Q_c2=maxK2)
Path(f'e07_quiet_k_full_poly_{case}.json').write_text(json.dumps(res,indent=2))
print('COMPLETE THREE NATIVE FULL SU2',case,ncount,sumP,'Qe',mQ,'physical common',common,'actual signed quiet k c1',avgH,'max nodal',maxH,'actual second-degree c2',K_c2,'Qe c2',K_c2_e,flush=True)
