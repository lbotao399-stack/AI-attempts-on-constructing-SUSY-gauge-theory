import numpy as np
rng=np.random.default_rng(20270102);F=8;G=4;fp=F//2;gp=G//2;err=0.;n=0
I=np.eye(F);J=np.eye(G)
def rnd(m,n):return rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
for rH in (1,2,3):
 rP=fp-gp+rH
 for trial in range(15):
  U=np.linalg.qr(rnd(F,F))[0][:,:rP]
  frame=np.linalg.qr(rnd(G,G))[0];V=frame[:,:rH];W=frame[:,rH:]
  P=U@U.conj().T;H=V@V.conj().T
  p=(I-P)@rnd(F,F)@P;DP=p-p.conj().T
  h=(J-H)@rnd(G,G)@H;DH=h-h.conj().T
  Pd=DP@P-P@DP;Hd=DH@H-H@DH
  g=.1*rnd(F,F);gd=.1*rnd(F,F)
  B=I+(I-P)@g@P;Bd=-Pd@g@P+(I-P)@gd@P+(I-P)@g@Pd
  RB=Bd@np.linalg.inv(B)+B@DP@np.linalg.inv(B)
  S=rng.normal(size=(gp,fp))*.3;Sd=rng.normal(size=(gp,fp))*.1
  AF=np.block([[np.eye(fp),np.zeros((fp,fp))],[np.zeros((gp,fp)),S]])
  AG=np.block([[S.T,np.zeros((fp,gp))],[np.zeros((gp,gp)),np.eye(gp)]])
  AFd=np.block([[np.zeros((fp,fp)),np.zeros((fp,fp))],[np.zeros((gp,fp)),Sd]])
  AGd=np.block([[Sd.T,np.zeros((fp,gp))],[np.zeros((gp,gp)),np.zeros((gp,gp))]])
  A=np.hstack([AF@B@U,AG@W]);Ai=np.linalg.inv(A)
  K=U@Ai[:rP,:];T=W@Ai[rP:,:]
  DF=AFd@B+AF@Bd+AF@B@DP;DG=AGd+AG@DH
  Ad=np.hstack([DF@U,DG@W]);Aid=-Ai@Ad@Ai
  Kd=DP@K+U@Aid[:rP,:];Td=DH@T+W@Aid[rP:,:]
  M=B@K@AF;Ep=T@AF;Eh=B@K@AG@H;Y=-T@AG@H
  Md=Bd@K@AF+B@Kd@AF+B@K@AFd
  Edp=Td@AF+T@AFd
  Edh=Bd@K@AG@H+B@Kd@AG@H+B@K@AGd@H+B@K@AG@Hd
  Yd=-(Td@AG@H+T@AGd@H+T@AG@Hd)
  pred=[(I-M)@RB@M+B@K@(AFd@(I-M)-DG@Ep),
        DH@Ep+T@AFd@(I-M)-Ep@RB@M-T@DG@Ep,
        (I-M)@RB@Eh+B@K@(DG@(H+Y)-AFd@Eh)-Eh@DH,
        DH@Y-Y@DH+T@AFd@Eh+Ep@RB@Eh-T@DG@(H+Y)]
  e=max(np.max(np.abs(a-b)) for a,b in zip((Md,Edp,Edh,Yd),pred))
  e=max(e,np.max(np.abs(Kd-(DP@K-K@DF@K-K@DG@T))),np.max(np.abs(Td-(DH@T-T@DF@K-T@DG@T))))
  e=max(e,abs(np.trace(Ai@Ad)-np.trace(K@DF)-np.trace(T@DG)))
  # generic random rank matrices can be nearly singular; relative scale for derivative diagnostic
  scale=max(1.,*(np.max(np.abs(x)) for x in (Md,Edp,Edh,Yd,Kd,Td)))
  err=max(err,e/scale);assert e/scale<1e-10,(trial,rH,e,scale)
  n+=1
print(n,'generic moving projection/graph/column derivative diagnostics; max relative error',err,'PASS')
