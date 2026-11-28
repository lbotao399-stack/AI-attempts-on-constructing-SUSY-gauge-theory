from pathlib import Path
s=Path('e07_quiet_k_full_poly.py').read_text()
pre=s[:s.index('ZAk=')]
pre=pre.replace("e07_hess_k_den_ports.py","e07_quiet_kl_den_ports.py").replace("e07_k_c2_setup_","e07_kl_product_setup_")
exec(pre)
LL=block_diag(*[bas(PP[6+h])for h in (0,1)]); RL=block_diag(*[bas(PP[6+h])for h in (1,0)])
ii={'k':Ki,'l':Li}; lb={'k':LK,'l':LL}; rb={'k':RK.conj().T,'l':RL.conj().T}
ZA=np.column_stack([mm(mm(U10,get(Zi,ii[i])),lb[i])for i in 'kl'])
ZX=np.vstack([mm(mm(rb[i],get(ii[i],Zi)),L10)for i in 'kl'])
Zxx=np.block([[mm(mm(rb[i],get(ii[i],ii[j])),lb[j]) for j in 'kl'] for i in 'kl'])
Bxx=np.vstack([mm(mm(rb[i],get(ii[i],[o])),S)for i in 'kl'])
PZ=np.array([np.column_stack([mm((src(z,I)-can)[:,ids(ii[i])],lb[i])for i in 'kl'])for z,_ in rn])
mp.mp.dps=65
def uc(n):return (n+1)*mp.besseli(n+1,48)/mp.besseli(1,48)
m1=(3-uc(2))/4
m2=(10-5*uc(2)+uc(4))/16
# U4=16 x^4-12 x²+1, s²=(10-5U2+U4)/16.
u=m2/m1; b=m1*m1/m2
assert 0<u<1 and 0<b<1
print('exact radial two node witness',m1,m2,u,b,flush=True)
angles=np.array([v for v in ys if next(x for x in v if x!=0)>0])
def ep(z,a=0):
 return np.asarray([mm(mm(LK.conj().T,Ea(3,I,np.r_[np.sqrt(1-z),v*np.sqrt(z)])),RK)for v in (ys if a else angles)])
# At intermediate radial s antipodal n are NOT the same raw Wilson update.
# Use full 12 angular vertices; only s=1 would permit six antipodal reps.
delta=ep(float(u),1)
from scipy.linalg.blas import zgemm
def pf_product(M):
 U,R=np.linalg.qr(M)
 assert np.linalg.norm(zgemm(1.,U,R)-M)<2e-13
 w=np.diag(R); t=np.prod(w.real*w.real+w.imag*w.imag)
 assert .02<t<3
 return np.sqrt(np.sqrt(t))

mmB=lambda a,b:np.einsum('...ij,...jk->...ik',a,b,optimize=False)
def factor(J,r):
 lu=J.copy();d=r.copy();l=np.ones(J.shape[:-2])
 for h in range(12):
  p=lu[...,h,h]; assert np.min(abs(p))>.88
  l*=p.real*p.real+p.imag*p.imag
  if h<11:
   z=lu[...,h+1:,h]/p[...,None]
   lu[...,h+1:,h+1:]-=z[...,None]*lu[...,None,h,h+1:]
   d[...,h+1:,:]-=z[...,None]*d[...,None,h,:]
 for h in range(11,-1,-1):
  if h<11:d[...,h,:]-=np.einsum('...i,...ij->...j',lu[...,h,h+1:],d[...,h+1:,:],optimize=False)
  d[...,h,:]/=lu[...,h,h,None]
 assert np.max(abs(mmB(J,d)-r))<1e-14
 return d,np.sqrt(np.sqrt(l))
tr=lambda v:np.einsum('ij,...ji->...',A.G[0],v,optimize=False).real
T=np.zeros((2,2,2)); Qe=np.zeros((2,2,4)); ZMAX=0.
It=np.eye(120); Iq=np.eye(12); rhs=np.c_[B0,GC,ZA]
Etmp=Econst.copy(); Etmp[ps,ps]=0; ncount=0
for j,(zr,wr0) in enumerate(rn):
 F=src(I,zr)
 yr=LP0+mm(F[:,ids(Zi)],L10)[None,:,:]
 bs=SP0+mm(F[:,srci],S)[None,:,:]
 yx=PZ+np.column_stack([mm(F[:,ids(ii[i])],lb[i])for i in 'kl'])[None,:,:]
 Etmp[rr,rr]=Pframe[j]
 for idx,(we,cd) in enumerate(es):
  for k,v in cd.items():Etmp[spl[k],spl[k]]=v
  J=It+zgemm(1.,Etmp,Z10)
  EJ=zgemm(1.,Etmp,rhs)
  X=np.linalg.solve(J,EJ)
  assert np.max(abs(zgemm(1.,J,X)-EJ))<1e-14
  XP=X[:,4:16]; XZ=X[:,16:]
  Jp=Iq+mmB(EP,Z10[ps,ps]-mm(GR,XP))
  V=mmB(EP,np.c_[B0[ps]-mm(GR,X[:,:4]),ZA[ps]-mm(GR,XZ)])
  vp,fp=factor(Jp,V)
  YA=yr[:,:,ps]-mmB(yr,XP)
  g0=tr(bs-mmB(yr,X[:,:4])-mmB(YA,vp[:,:,:4]))
  al=yx-mmB(yr,XZ)-mmB(YA,vp[:,:,4:])
  ZX1=ZX[:,ps]-mm(ZX,XP)
  bb=Bxx-mm(ZX,X[:,:4])-mmB(ZX1,vp[:,:,:4])
  C=Zxx-mm(ZX,XZ)-mmB(ZX1,vp[:,:,4:])
  f0=fp*pf_product(J)
  vals=np.zeros((2,2,36,2))
  for h in range(13):
   if h==0:
    Fk=f0; gk=g0; L=al[:,:,12:]; R=bb[:,12:,:]; G=C[:,12:,12:]
   else:
    d=delta[h-1]; Jk=Iq+mmB(d,C[:,:12,:12])
    r0=np.concatenate((bb[:,:12,:],C[:,:12,12:]),axis=-1)
    Xk,fk=factor(Jk,mmB(d,r0))
    Fk=f0*fk; gk=g0-tr(mmB(al[:,:,:12],Xk[:,:,:4]))
    L=al[:,:,12:]-mmB(al[:,:,:12],Xk[:,:,4:])
    R=bb[:,12:,:]-mmB(C[:,12:,:12],Xk[:,:,:4])
    G=C[:,12:,12:]-mmB(C[:,12:,:12],Xk[:,:,4:])
   ik=int(h!=0); wk=1 if not ik else 1/12
   vals[ik,0,:,0]+=wk*Fk*gk
   vals[ik,0,:,1]+=wk*Fk
   JJ=Iq+np.einsum('aij,bjk->abik',delta,G,optimize=False)
   BB=np.einsum('aij,bjk->abik',delta,R,optimize=False)
   XL,fl=factor(JJ,BB); FF=Fk[None,:]*fl
   gg=gk[None,:]-tr(mmB(L[None,:,:,:],XL))
   vals[ik,1,:,0]+=wk*np.mean(FF*gg,axis=0)
   vals[ik,1,:,1]+=wk*np.mean(FF,axis=0)
   if (j,idx,h)==(0,0,3):
    kk0=17;l0=5
    DD=block_diag(delta[h-1],delta[l0]); HH=np.eye(24)+mm(DD,C[kk0]); SW=np.linalg.solve(HH,mm(DD,bb[kk0]))
    gtest=g0[kk0]-tr(mm(al[kk0],SW)); ptest=f0[kk0]*pf_product(HH)
    assert abs(gtest-gg[l0,kk0])<2e-15 and abs(ptest-FF[l0,kk0])<2e-14
    print('actual coupled 24 QR/source replay',case,gtest,ptest,flush=True)
  z1=wr0*we*np.einsum('p,abpq->abq',wp,vals,optimize=False)
  T+=z1; Qe+=z1[...,0,None]*zs[idx]
  ZMAX=max(ZMAX,float(np.max(abs(vals[...,0]))))
  ncount+=36
  if j==0 and idx==0 and 'control' in sys.argv:raise SystemExit(0)
  if j==0 and idx in (0,7,31,127):print('first e clock',case,idx,flush=True)
 if j%2==1:print('native joint k/l',case,j+1,ncount,T,flush=True)
assert ncount==356400
bf=float(b); a=np.array([1-bf,bf]); ba=np.einsum('a,b,abc->c',a,a,T); ki=np.einsum('a,ac->c',a,T[:,0])
ce=np.einsum('a,b,abc->c',a,a,Qe)
old=json.loads(Path(f'e07_quiet_k_full_poly_{case}.json').read_text())
q0=np.array([float(old['Q']),float(old['P'])]); kc1=np.array(old['K_QP_c1']);kc2=np.array(old['K_QP_c2'])
assert np.max(abs(ki-(q0+float(m1)*kc1+float(m2)*kc2)))<3e-12
d=dict(case=case,count=ncount,radial_s=str(u),radial_mass=str(b),mu1=str(m1),mu2=str(m2),common_no_kl=old['raw_common'],matrix_QP=T.tolist(),matrix_Qe=Qe.tolist(),k_only=ki.tolist(),kl=ba.tolist(),delta_l=(ba-ki).tolist(),joint_Qe=ce.tolist(),max_Q=ZMAX)
Path(f'e07_quiet_kl_joint_product_{case}.json').write_text(json.dumps(d,indent=2))
a=json.loads(Path(f'e07_quiet_kl_joint_moment_{case}.json').read_text())
assert a['count']==d['count'] and a['radial_s']==d['radial_s']
metrics=['matrix_QP','matrix_Qe','kl','joint_Qe']
diff={x:float(np.max(np.abs(np.asarray(a[x])-d[x]))) for x in metrics}
assert max(diff.values())<1e-13
print('ACTUAL KL sqrt-product direct table',case,'vs old log/exp',diff,flush=True)


