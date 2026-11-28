from pathlib import Path
s=Path('e07_kl_mass_full_e_r_ports.py').read_text()
s=s[:s.index('# Whole physical e and r.')].replace('full_er_','full_erp_').replace('whole_er_new','whole_erp_new')
exec(s)
from scipy.linalg.blas import zgemm
mf=lambda a,b:zgemm(1.,a,b)
bm=lambda a,b:np.einsum('...ij,...jk->...ik',a,b,optimize=False)
tr=lambda x:np.einsum('ij,...ji->...',A.G[0],x,optimize=False).real
I144=np.eye(144);I12=np.eye(12)
RR=spl[ri]; PP0=spl[pi]; ids0=np.r_[np.arange(RR.start,RR.stop),np.arange(PP0.start,PP0.stop)]
rw=np.array([v for _,v in rn])
re=np.array([proj(ri,z)for z,_ in rn]);pe=np.array([proj(pi,z)for z,_ in rn])
def getsource(H0):
 global G0h
 G0h=H0.reshape(1296,4,3,len(didx))
 C=src(I,I)
 U=[src(z,I)-C for z,_ in rn];V=[src(I,z)for z,_ in rn]
 F=np.array([np.array(U)+v for v in V])
 return bm(F[:,:,:,ids(ss0)],LLfull),bm(F[:,:,:,srci],S)
YL,G=getsource(H);YML,GM=getsource(HT)
fix=EJ.copy();fix[RR,RR]=0;fix[PP0,PP0]=0
rhs=np.c_[B,Z[:,ids0]];rhsm=np.c_[BT,ZT[:,ids0]]
LZ=Z[ids0];LZT=ZT[ids0];VZ=Z[ids0][:,ids0];VZT=ZT[ids0][:,ids0]
P0=np.eye(12)
tot=np.zeros(4);mmx=np.zeros(3);hist=[]; import time; t0=time.perf_counter()
def detpos(D):
 vv=np.diagonal(D,axis1=-2,axis2=-1)
 return np.sqrt(np.sqrt(np.prod(vv.real**2+vv.imag**2,axis=-1)))
for i,(we,dj) in enumerate(es):
 for sl,dt in dj.items():fix[spl[sl],spl[sl]]=dt
 JA=I144+mf(fix,Z); JAm=mf(fix,ZT)
 tA=np.c_[mf(fix,rhs),JAm];ta=np.linalg.solve(JA,tA)
 T=ta[:,:28]; TMP=mf(fix,rhsm)-mf(JAm,T);TM=np.linalg.solve(JA,TMP)
 assert max(np.max(abs(mf(JA,ta)-tA)),np.max(abs(mf(JA,TM)-TMP)))<1e-14
 D0=VZ-mf(LZ,T[:,4:]); Dm=VZT-mf(LZT,T[:,4:])-mf(LZ,TM[:,4:])
 B0=B[ids0]-mf(LZ,T[:,:4]); B1=BT[ids0]-mf(LZT,T[:,:4])-mf(LZ,TM[:,:4])
 # e-shared projected left/source transport for both r/p.
 left=YL[:,:,:,ids0]-bm(YL,T[:,4:]); leftm=YML[:,:,:,ids0]-bm(YML,T[:,4:])-bm(YL,TM[:,4:])
 gb=G-bm(YL,T[:,:4]);gbm=GM-bm(YML,T[:,:4])-bm(YL,TM[:,:4])
 JR=I12+bm(re,D0[:12,:12]);JRm=bm(re,Dm[:12,:12])
 rrhs=np.c_[B0[:12],D0[:12,12:]]
 rrhsm=np.c_[B1[:12],Dm[:12,12:]]
 rtarget=np.concatenate([bm(re,rrhs),JRm],axis=2)
 traw=np.linalg.solve(JR,rtarget);TR=traw[:,:,:16]
 rt_m=bm(re,rrhsm)-bm(JRm,TR);TRM=np.linalg.solve(JR,rt_m)
 assert max(np.max(abs(bm(JR,traw)-rtarget)),np.max(abs(bm(JR,TRM)-rt_m)))<1e-14
 CP=D0[12:,12:]-bm(D0[12:,:12],TR[:,:,4:])
 CPM=Dm[12:,12:]-bm(Dm[12:,:12],TR[:,:,4:])-bm(D0[12:,:12],TRM[:,:,4:])
 BP=B0[12:]-bm(D0[12:,:12],TR[:,:,:4])
 BPM=B1[12:]-bm(Dm[12:,:12],TR[:,:,:4])-bm(D0[12:,:12],TRM[:,:,:4])
 LR=left[:,:,:,:12]; LRM=leftm[:,:,:,:12]
 LP=left[:,:,:,12:]-bm(LR,TR[:,None,:,4:])
 LPM=leftm[:,:,:,12:]-bm(LRM,TR[:,None,:,4:])-bm(LR,TRM[:,None,:,4:])
 gR=gb-bm(LR,TR[:,None,:,:4]);gmR=gbm-bm(LRM,TR[:,None,:,:4])-bm(LR,TRM[:,None,:,:4])
 JP=I12+bm(pe[None,:,:,:],CP[:,None,:,:]); JPm=bm(pe[None,:,:,:],CPM[:,None,:,:])
 Prhs=np.concatenate((bm(pe[None,:,:,:],BP[:,None,:,:]),JPm),axis=-1)
 Praw=np.linalg.solve(JP,Prhs);Xp=Praw[...,:4]; Pmrhs=bm(pe[None,:,:,:],BPM[:,None,:,:])-bm(JPm,Xp)
 Xpm=np.linalg.solve(JP,Pmrhs)
 assert max(np.max(abs(bm(JP,Praw)-Prhs)),np.max(abs(bm(JP,Xpm)-Pmrhs)))<1e-14
 g=tr(gR-bm(LP,Xp));gm=tr(gmR-bm(LPM,Xp)-bm(LP,Xpm))
 ell=FlogT+np.trace(ta[:,28:]).real/2+np.trace(traw[:,:,16:],axis1=-2,axis2=-1).real[:,None]/2+np.trace(Praw[...,4:],axis1=-2,axis2=-1).real/2
 UA,RA=np.linalg.qr(JA);UR,RR0=np.linalg.qr(JR);UP,RP=np.linalg.qr(JP)
 assert np.linalg.norm(mf(UA,RA)-JA)<5e-14 and np.linalg.norm(mf(UA.conj().T,UA)-I144)<8e-14
 assert max(np.max(abs(bm(UR,RR0)-JR)),np.max(abs(bm(UP,RP)-JP)))<1e-14
 PF=detpos(RA)*detpos(RR0)[:,None]*detpos(RP)
 assert np.min(PF)>.8 and np.max(PF)<1.2
 if i in (0,19,127,274):
  r=(3*i+11)%36;p=(2*i+13)%36
  ek=fix.copy();ek[RR,RR]=re[r];ek[PP0,PP0]=pe[p]
  j0=I144+mf(ek,Z);j1=mf(ek,ZT)
  x=np.linalg.solve(j0,np.c_[mf(ek,B),j1]);xm=np.linalg.solve(j0,mf(ek,BT)-mf(j1,x[:,:4]))
  gh=tr(G[r,p]-mf(YL[r,p],x[:,:4]));ghm=tr(GM[r,p]-mf(YML[r,p],x[:,:4])-mf(YL[r,p],xm))
  eh=FlogT+np.trace(x[:,4:]).real/2
  assert max(abs(gh-g[r,p]),abs(ghm-gm[r,p]),abs(eh-ell[r,p]))<2e-13
 summary=np.stack((PF,PF*g,PF*ell,PF*(gm+g*ell)),axis=-1)
 projmean=np.einsum('i,j,ijk->k',rw,rw,summary,optimize=False);tot+=we*projmean
 for j,val in enumerate((g,gm,ell)):mmx[j]=max(mmx[j],float(max(abs(val).flat)))
 hist.append([float(we),*projmean.tolist()])
 if i in (0,19,127,274):print('joint e/r/p native direct-tangent matched',case,i,time.perf_counter()-t0,flush=True)
d=dict(case=case,scope='full e and r and p Haar, original native w-center; k1 l9 fixed',count=275*36*36,tot=tot.tolist(),max_g_gm_l=mmx.tolist(),source_caps=[float(np.linalg.norm(y.reshape(1296,-1),axis=1).max())for y in (YL,YML)],elapsed=time.perf_counter()-t0,by_e=hist)
Path(f'e07_kl_mass_full_e_r_p_{case}.json').write_text(json.dumps(d,indent=2))
print('actual e/r/p complete',case,tot,d['elapsed'],flush=True)

