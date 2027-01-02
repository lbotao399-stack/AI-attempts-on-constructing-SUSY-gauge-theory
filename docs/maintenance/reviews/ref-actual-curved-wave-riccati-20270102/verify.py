import numpy as np
rng=np.random.default_rng(20270102)
F=8;G=4;fp=F//2;gp=G//2
Qm=np.diag([0.]*fp+[1.]*gp);Qp=np.eye(fp+gp)-Qm
Pm=np.diag([0.]*gp+[1.]*gp);Pp=np.eye(G)-Pm
err=0.;n=0
for rankH in (1,2,3):
 rankP=fp-gp+rankH
 for trial in range(5):
  U=np.linalg.qr(rng.normal(size=(F,F))+1j*rng.normal(size=(F,F)))[0][:,:rankP]
  h=np.linalg.qr(rng.normal(size=(G,G))+1j*rng.normal(size=(G,G)))[0]
  V=h[:,:rankH];W=h[:,rankH:];P=U@U.conj().T;H=V@V.conj().T
  C=(np.eye(F)-P)@(.1*(rng.normal(size=(F,F))+1j*rng.normal(size=(F,F))))@P;B=np.eye(F)+C
  S0=rng.normal(size=(gp,fp))*.3
  def matrices(z):
   S=np.exp(z/2)*S0
   AF=np.block([[np.eye(fp),np.zeros((fp,fp))],[np.zeros((gp,fp)),S]])
   AG=np.block([[S.conj().T,np.zeros((fp,gp))],[np.zeros((gp,gp)),np.eye(gp)]])
   A=np.hstack([AF@B@U,AG@W]);Ai=np.linalg.inv(A)
   K=U@Ai[:rankP,:];T=W@Ai[rankP:,:]
   M=B@K@AF;ep=T@AF;eh=B@K@AG@H;Y=-T@AG@H
   return AF,AG,A,Ai,K,T,M,ep,eh,Y
  *_,A0,Ai0,K0,T0,M0,ep0,eh0,Y0=matrices(0.)
  for z in (-.1,.05,.2):
   AF,AG,A,Ai,K,T,M,ep,eh,Y=matrices(z)
   AFd=Qm@AF/2;AGd=Qp@AG/2
   Ad=np.hstack([AFd@B@U,AGd@W]);Aid=-Ai@Ad@Ai
   Kd=U@Aid[:rankP,:];Td=W@Aid[rankP:,:]
   lhs=[B@(Kd@AF+K@AFd),Td@AF+T@AFd,
        B@(Kd@AG@H+K@AGd@H),-(Td@AG@H+T@AGd@H)]
   rhs=[-eh@Pp@ep,((np.eye(G)-H-Y)@Pm-np.eye(G)/2)@ep,
        eh/2-eh@Pm@(H+Y),(np.eye(G)-H-Y)@Pm@(H+Y)]
   e=max(np.max(np.abs(a-b)) for a,b in zip(lhs,rhs))
   trace=np.trace(Ai@Ad);tr2=(gp-rankH)/2+np.trace(H@Pm@(H+Y))
   Fz=V.conj().T@np.diag([1]*gp+[np.exp(z)]*gp)@(H+Y0)@V
   ratio=np.linalg.det(A)/np.linalg.det(A0);ratio2=np.exp(z*(gp-rankH)/2)*np.linalg.det(Fz)
   e=max(e,abs(trace-tr2),abs(ratio-ratio2));err=max(err,e)
   assert e<1e-9,e
   n+=1
print(n,'generic curved compression algebra diagnostics including unequal allowed algebraic ranks; max error',err,'PASS')
