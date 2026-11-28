from pathlib import Path
s=Path('e07_kl_mass_full_e_r_p_ports.py').read_text()
s=s.replace("full_erp_","full_erp_klcap_").replace("whole_erp_new","whole_erp_klcap_new")
s=s.replace('np.arange(PP0.start,PP0.stop)]','np.arange(PP0.start,PP0.stop),np.arange(120,144)]')
s=s.replace('for i,(we,dj) in enumerate(es):','''import os
stride=int(os.environ.get('SUSY_QUIET_STRIDE','10'))
cols=np.arange(24,48)
a1=.0988278766137789
qa=np.r_[I[None,:],np.c_[np.full(12,np.sqrt(1-a1)),ys*np.sqrt(a1)]]
def qp(B,R,zz):return mm(mm(B.conj().T,Ea(3,I,zz)),R)
kee=np.array([qp(LK,RK,z)-EJ[120:132,120:132]for z in qa])
lee=np.array([qp(LL,RL,z)-EJ[132:144,132:144]for z in qa])
caps=np.zeros(11); count=0
for i,(we,dj) in enumerate(es):
 if i%stride!=stride//2 and not (i in (0,19,127,274)):continue''')
s=s.replace('T=ta[:,:28]','T=ta[:,:52]')
s=s.replace('TR=traw[:,:,:16]','TR=traw[:,:,:40]')
s=s.replace('JP=I12+bm(pe[None,:,:,:],CP[:,None,:,:]); JPm=bm(pe[None,:,:,:],CPM[:,None,:,:])', '''JP=I12+bm(pe[None,:,:,:],CP[:,None,:12,:12]); JPm=bm(pe[None,:,:,:],CPM[:,None,:12,:12])''')
s=s.replace('Prhs=np.concatenate((bm(pe[None,:,:,:],BP[:,None,:,:]),JPm),axis=-1)','Prhs=np.concatenate((bm(pe[None,:,:,:],BP[:,None,:12,:]),bm(pe[None,:,:,:],CP[:,None,:12,12:])),axis=-1)')
lo=s.index(' Praw=np.linalg.solve(JP,Prhs);')
s=s[:lo]+"""
 Praw=np.linalg.solve(JP,Prhs);Xp=Praw[...,:4]; Zp=Praw[...,4:]
 prj=np.concatenate((bm(pe[None,:,:,:],BPM[:,None,:12,:]),bm(pe[None,:,:,:],CPM[:,None,:12,12:])),axis=-1)
 Pmrhs=prj-bm(JPm,Praw); Pm=np.linalg.solve(JP,Pmrhs)
 assert max(np.max(abs(bm(JP,Praw)-Prhs)),np.max(abs(bm(JP,Pm)-Pmrhs)))<1e-14
 C=CP[:,None,12:,12:]-bm(CP[:,None,12:,:12],Zp)
 Cm=CPM[:,None,12:,12:]-bm(CPM[:,None,12:,:12],Zp)-bm(CP[:,None,12:,:12],Pm[...,4:])
 v0=BP[:,None,12:]-bm(CP[:,None,12:,:12],Xp)
 v1=BPM[:,None,12:]-bm(CPM[:,None,12:,:12],Xp)-bm(CP[:,None,12:,:12],Pm[...,:4])
 u0=LP[...,12:]-bm(LP[...,:12],Zp)
 u1=LPM[...,12:]-bm(LPM[...,:12],Zp)-bm(LP[...,:12],Pm[...,4:])
 if i in (0,19,127,274):
  r=(3*i+11)%36;p=(2*i+13)%36
  ek=fix.copy();ek[RR,RR]=re[r];ek[PP0,PP0]=pe[p]
  z1=I144+mf(ek,Z);z1m=mf(ek,ZT); 
  rr=np.c_[B,Z[:,120:]]; rrm=np.c_[BT,ZT[:,120:]]
  x=np.linalg.solve(z1,mf(ek,rr));xm=np.linalg.solve(z1,mf(ek,rrm)-mf(z1m,x))
  assert np.max(abs(Z[120:,120:]-mf(Z[120:],x[:,4:])-C[r,p]))<2e-13
  assert np.max(abs(ZT[120:,120:]-mf(ZT[120:],x[:,4:])-mf(Z[120:],xm[:,4:])-Cm[r,p]))<2e-13
  assert np.max(abs(B[120:]-mf(Z[120:],x[:,:4])-v0[r,p]))<2e-13
  assert np.max(abs(BT[120:]-mf(ZT[120:],x[:,:4])-mf(Z[120:],xm[:,:4])-v1[r,p]))<2e-13
  assert np.max(abs(YL[r,p,:,120:]-mf(YL[r,p],x[:,4:])-u0[r,p]))<2e-13
  assert np.max(abs(YML[r,p,:,120:]-mf(YML[r,p],x[:,4:])-mf(YL[r,p],xm[:,4:])-u1[r,p]))<2e-13
 def Fro(x):return np.linalg.norm(x.reshape(36,36,-1),axis=-1)
 def O(x):return np.sqrt(np.linalg.norm(x,ord=1,axis=(-2,-1))*np.linalg.norm(x,ord=np.inf,axis=(-2,-1)))
 # exact finite affine first log-density trace ranges of both quiet updates.
 tf=[]
 for D in (C,Cm):
  t=np.einsum('aij,rpji->rpa',kee,D[...,:12,:12],optimize=False).real
  v=np.einsum('aij,rpji->rpa',lee,D[...,12:,12:],optimize=False).real
  tf.append(np.maximum(abs(t.min(axis=-1)+v.min(axis=-1)),abs(t.max(axis=-1)+v.max(axis=-1))))
 this=[O(C),O(Cm),Fro(C),Fro(Cm),Fro(u0),Fro(u1),Fro(v0),Fro(v1),tf[0],tf[1],np.max(abs(C),axis=(-2,-1))]
 caps=np.maximum(caps,[float(np.max(t))for t in this])
 count+=1296
 if i in (0,19,127,274):print('verified quiet mixed direct old reference',case,i,count,caps,flush=True)
names=['C_op_gu','Cm_op_gu','C_fro','Cm_fro','Y_fro','Ym_fro','B_fro','Bm_fro','trace_Delta_C','trace_Delta_Cm','C_linf']
out=dict(case=case,stride=stride,count=count,order=names,caps=dict(zip(names,caps.tolist())),scope='exact true old k1/l9 reference transports at selected e strata, covers all p/r for each selected e',elapsed=time.perf_counter()-t0)
Path(f'e07_kl_mass_quiet_transport_{stride}_{case}.json').write_text(json.dumps(out,indent=2))
print('actual quiet conditional port caps',case,out,flush=True)
"""
exec(s)

