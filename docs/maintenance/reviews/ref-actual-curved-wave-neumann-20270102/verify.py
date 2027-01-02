import numpy as np
rng=np.random.default_rng(20270102)
F=8;G=4;fp=F//2;gp=G//2
Pm=np.diag([0.]*gp+[1.]*gp)
err=0.;n=0
for rankH in (1,2,3):
 rankP=fp-gp+rankH
 for trial in range(5):
  U=np.linalg.qr(rng.normal(size=(F,F))+1j*rng.normal(size=(F,F)))[0][:,:rankP]
  V0=np.linalg.qr(rng.normal(size=(G,G))+1j*rng.normal(size=(G,G)))[0]
  V=V0[:,:rankH];W=V0[:,rankH:];P=U@U.conj().T;H=V@V.conj().T
  C=(np.eye(F)-P)@(.1*(rng.normal(size=(F,F))+1j*rng.normal(size=(F,F))))@P;B=np.eye(F)+C
  S0=rng.normal(size=(gp,fp))*.3
  def matrices(z):
   S=np.exp(z/2)*S0
   AF=np.block([[np.eye(fp),np.zeros((fp,fp))],[np.zeros((gp,fp)),S]])
   # analytic continuation: the same scalar occurs in both column factors
   AG=np.block([[np.exp(z/2)*S0.T,np.zeros((fp,gp))],[np.zeros((gp,gp)),np.eye(gp)]])
   A=np.hstack([AF@B@U,AG@W]);Ai=np.linalg.inv(A)
   K=U@Ai[:rankP,:];T=W@Ai[rankP:,:]
   return B@K@AF,T@AF,B@K@AG@H,-T@AG@H
  M0,ep0,eh0,Y0=matrices(0.)
  for z in (-.1,.05,.2,.05+.02j):
   M,ep,eh,Y=matrices(z)
   I=np.eye(G);Ih=I-H
   J=I+(np.exp(-z)-1)*(Ih-Y0)@Pm@Ih
   Fz=I+(np.exp(z)-1)*H@Pm@(H+Y0)
   Ji=np.linalg.inv(J);Fi=np.linalg.inv(Fz)
   pred=[M0+(1-np.exp(-z))*eh0@Pm@Ji@ep0,
         np.exp(-z/2)*Ji@ep0,np.exp(z/2)*eh0@Fi,
         Ih@np.diag([1]*gp+[np.exp(z)]*gp)@(H+Y0)@Fi@H]
   e=max(np.max(np.abs(a-b)) for a,b in zip((M,ep,eh,Y),pred));err=max(err,e)
   assert e<1e-9,e
   n+=1
print(n,'generic finite-wave curved compression diagnostics including analytic complex line, max error',err,'PASS')
