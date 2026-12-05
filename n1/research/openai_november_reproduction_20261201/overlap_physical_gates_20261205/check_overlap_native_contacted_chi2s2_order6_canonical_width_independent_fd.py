import numpy as np,itertools,sys
np.set_printoptions(precision=14)
i=1j; I2=np.eye(2,dtype=complex); I=np.eye(4,dtype=complex)
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-i],[i,0]],complex); sz=np.diag([1,-1]).astype(complex)
g=np.array([np.kron(sx,I2),np.kron(sy,I2),np.kron(sz,sx),np.kron(sz,sy)])
ch=g[0]@g[1]@g[2]@g[3]
def dd1(a,b):return 0. if a*b>0 else 2/(abs(a)+abs(b))
def dd2(a,b,c):
 vals=[a,b,c]; pos=[x for x in vals if x>0];neg=[x for x in vals if x<0]
 if len(pos)==3 or len(neg)==3:return 0.
 if len(pos)==2:return -2/((pos[0]-neg[0])*(pos[1]-neg[0]))
 return 2/((pos[0]-neg[0])*(pos[0]-neg[1]))
def calc(N,b=None):
 assert N%2==0
 V=N**4; nco=N//b if b else 0
 if b: assert N%b==0 and b==3 and nco%2==0
 hf=[-.002,-.001,0.,.001,.002] if N==6 and b else []
 qstats=np.zeros(2,dtype=complex); raw=0j; dermax=0.; dbase=0.
 if b:
  Z=np.zeros((3,nco**4*4,8),complex); GS=np.zeros((8,8),complex)
  F={d:np.zeros((nco**4*4,nco**4*4),complex) for d in range(3)}
  Fa=[np.zeros_like(F[0]) for z in hf]
  Za=[np.zeros_like(Z[0]) for z in hf]
  rngs=list(itertools.product(range(b),repeat=4))
  rr=np.array(rngs); norm=b**-4
  def qcoef(p,d):
   return norm*np.sum(np.exp(1j*(rr@p))*(1j*rr[:,0])**d)
  def block(n,d):
   n=np.array(n);n[3]+=d*(nco//2)
   x=np.ravel_multi_index(tuple(n%nco),(nco,)*4);return slice(4*x,4*x+4)
 for s in itertools.product(range(N),range(N),range(N),range(N//2)):
  t=(*s[:3],s[3]+N//2)
  def free(n):
   p=(np.array(n)+[0,0,0,.5])*(2*np.pi/N); w=np.sum(1-np.cos(p))-1
   A=w*I+1j*np.einsum('i,ijk->jk',np.sin(p),g)
   r=np.sqrt(w*w+np.sum(np.sin(p)**2)); H=ch@A
   D=(I+A/r)/2;G=np.linalg.inv(D)
   E=[(I+e*H/r)/2 for e in [1,-1]]
   return p,r,H,E,D,G
  p,r,H,E,D,G=free(s); pp,rrr,Hq,Eq,Dq,Gq=free(t);
  J=1j
  A=ch@(J*(-1j*np.sin(p[0])*I+np.cos(p[0])*g[0])); Astar=A.conj().T
  Ha=ch@(J*J*(-np.cos(p[0])*I+1j*np.sin(p[0])*g[0]))
  def off(r,E,rq,Eq,A):
   S=np.zeros((4,4),complex)
   for f,e in enumerate([1,-1]):
    for h,k in enumerate([1,-1]):
     S+=dd1(e*r,k*rq)*(E[f]@A@Eq[h])
   return S
  def diag(r,E,rq,Eq,A,Astar):
   S=off(r,E,r,E,Ha)
   for f,e in enumerate([1,-1]):
    for h,k in enumerate([1,-1]):
     for d,l in enumerate([1,-1]):
      S+=2*dd2(e*r,k*rq,l*r)*(E[f]@A@Eq[h]@Astar@E[d])
   return S
  D1=ch@off(r,E,rrr,Eq,A)/2; D1q=ch@off(rrr,Eq,r,E,Astar)/2
  D2=ch@diag(r,E,rrr,Eq,A,Astar)/2; D2q=ch@diag(rrr,Eq,r,E,Astar,A)/2
  G1=-G@D1@Gq;G1q=-Gq@D1q@G
  G2=2*G@D1@Gq@D1q@G-G@D2@G; G2q=2*Gq@D1q@G@D1@Gq-Gq@D2q@Gq
  raw+=np.trace(G@D2+Gq@D2q-2*G@D1@Gq@D1q)
  if b:
   P=[p,pp]; S=[s,t]
   gg=( (G,Gq),(G1,G1q),(G2,G2q) )
   for d in range(3):
    for da in range(d+1):
     for dg in range(d-da+1):
      db=d-da-dg; multin=1 if d<2 or max(da,dg,db)==2 else 2
      for h in range(2):
       hp=h^(dg%2)
       F[d][block(S[h],da),block(S[hp],db)] += multin*qcoef(P[h],da)*np.conj(qcoef(P[hp],db))*gg[dg][h]
   if s[:3]==(0,0,0):
    for p0,s0,gg0,gg2 in [(p,s,G,G2),(pp,t,Gq,G2q)]:
     cs=np.concatenate([np.exp(-1j*p0[3]*t0)*I/np.sqrt(N) for t0 in (1,4)],axis=1)
     GS+=cs.conj().T@gg0@cs
     for d in range(3):Z[d][block(s0,d),:]+=qcoef(p0,d)*gg0@cs
     Z[2][block(s0,0),:]+=qcoef(p0,0)*gg2@cs
  if N<=6:
   full0=np.block([[H,np.zeros_like(H)],[np.zeros_like(H),Hq]])
   Gam=np.kron(np.eye(2),ch); dh1=np.block([[np.zeros_like(A),A],[Astar,np.zeros_like(A)]])
   dh2=np.kron(np.eye(2),Ha)
   def eval_pol(z,return_G=False):
    Z=np.kron(np.array([[0,1],[1,0]],complex),I)
    Cp=(np.cos(z)*np.eye(8)+1j*np.sin(z)*Z)
    # Actual e^{i z (-1)^t} centered temporal pi mode on spatial shift, not a truncated H Taylor.
    A0=np.kron(np.eye(2),I)
    dA=np.kron(np.eye(2),-np.cos(p[0])*I+1j*np.sin(p[0])*g[0])
    sA=np.kron(np.eye(2),-1j*np.sin(p[0])*I+np.cos(p[0])*g[0])
    Hnew=full0+Gam@((np.cos(z)-1)*dA+1j*np.sin(z)*Z@sA)
    la,U=np.linalg.eigh(Hnew); Dnew=(np.eye(8)+Gam@((U*np.sign(la))@U.conj().T))/2
    return np.linalg.inv(Dnew) if return_G else np.linalg.slogdet(Dnew)[1]
   for iz,z in enumerate(hf):
    Gz=eval_pol(z,True)
    qc=np.array([[norm*np.sum(np.exp(1j*(rr@p0))*f(z*rr[:,0])) for f in [np.cos,lambda h:1j*np.sin(h)]] for p0 in P])
    if s[:3]==(0,0,0):
     cc=[np.concatenate([np.exp(-1j*P[j][3]*tt)*I/np.sqrt(N) for tt in (1,4)],axis=1) for j in range(2)]
     for hp,hq,ap in itertools.product(range(2),repeat=3):
      Za[iz][block(S[hp],ap),:]+=qc[hp,ap]*Gz[4*hp:4*hp+4,4*hq:4*hq+4]@cc[hq]
    for hp,hq,ap,aq in itertools.product(range(2),repeat=4):
     Fa[iz][block(S[hp],ap),block(S[hq],aq)]+=qc[hp,ap]*np.conj(qc[hq,aq])*Gz[4*hp:4*hp+4,4*hq:4*hq+4]
   h=.001
   fd=(-(eval_pol(2*h)+eval_pol(-2*h))+16*(eval_pol(h)+eval_pol(-h))-30*eval_pol(0))/(12*h*h)
   dcur=np.trace(G@D2+Gq@D2q-2*G@D1@Gq@D1q).real
   dermax=max(dermax,abs(fd-dcur)); dbase+=fd
 print('N',N,'bare normalized g2 Pf',raw/(2*V),'direct diag normalized',dbase/(2*V) if N<=6 else '-', 'block FD err',dermax)
 if b:
  print('coarse identity residual',np.max(abs(F[0]+F[0].conj().T-2*np.eye(F[0].shape[0]))))
  for tau in [1]:
   U=np.linalg.inv(np.eye(F[0].shape[0])+tau*F[0]); contact=np.trace(U@(tau*F[2])-U@(tau*F[1])@U@(tau*F[1]))
   print('contact',b,tau,'normalized',contact/(2*V),'total',(contact+raw)/(2*V))
   # Explicit pilot: p=0 coarse spatial sum, two coarse times and fine t=1,4.
   E=np.zeros((8,nco**4*4),complex)
   for t0,h0 in itertools.product(range(2),repeat=2):E[t0*4:(t0+1)*4,block((0,0,0,h0),0)]=np.exp(2j*np.pi*(h0+.5)*t0/2)*I/np.sqrt(2)
   C=g[0]@g[2]; Cb=np.kron(np.eye(2),C); Gb=np.kron(np.eye(2),ch); Gc=np.kron(np.eye(nco**4),ch)
   R1=-tau*U@F[1]@U;R2=2*tau*tau*U@F[1]@U@F[1]@U-tau*U@F[2]@U
   LL0=3*Cb@E@U@E.conj().T
   LL2=-3*Cb@E@R2@E.conj().T/2
   MM0=3*Cb@E@U@Z[0]/np.sqrt(b)
   MM1=3*Cb@E@(R1@Z[0]+U@Z[1])/(1j*np.sqrt(b))
   MM2=-3*Cb@E@(R2@Z[0]+2*R1@Z[1]+U@Z[2])/(2*np.sqrt(b))
   KK=-Cb@(GS-tau*Gb@Z[0].conj().T@Gc@U@Z[0]);v=1/4
   for left,right in itertools.product(range(4),repeat=2):
    ll=[left,right+4]
    for a0,a1 in itertools.product(range(4),repeat=2):
     # fixed usual Euclidean spin reflection C gamma4 acts on the right original incoming column;
     # select basis pair by largest nonzero gamma4 entry, with phase restored below.
     ss=[a0,4+a1]
     refl=1; a2=LL2[ll[0],ll[1]];cc=KK[ss[0],ss[1]]*refl
     res=[M[np.ix_(ll,ss)].copy() for M in (MM0,MM1,MM2)]
     for m in res:m[:,1]*=refl
     M0,M1,M2=res; det=np.linalg.det(M0);
     pol=(M0[0,0]*M2[1,1]+M2[0,0]*M0[1,1]-M0[0,1]*M2[1,0]-M2[0,1]*M0[1,0])
     this=(-32*cc*2*a2-40*2*np.linalg.det(M1)+40*2*pol+80/3*det)*v**3/V**3
     measure=-det*(-1/24-1/(96*V)+((contact+raw)/(2*V))/2)/V**2
     if abs(det)>1e-8 and abs(a2*cc)>1e-8:print('chosen',left,right,a0,ss,refl,'a2',a2,'cc',cc,'det',det,'det1',np.linalg.det(M1),'pol',pol,'G4',-2*v*v*det/V**2,'operator',this,'measure',measure,'G6',this+measure)
   if hf:
    T=[];TT=[]
    for ff,zz in zip(Fa,Za):
     uu=np.linalg.inv(np.eye(ff.shape[0])+tau*ff)
     T.append(3*Cb@E@uu@zz/np.sqrt(b))
     TT.append(3*Cb@E@uu@E.conj().T)
    h=.001
    dos=[-T[4]+8*T[3]-8*T[1]+T[0],-T[4]+16*T[3]-30*T[2]+16*T[1]-T[0]]
    der1=dos[0]/(12*h*1j); der2=-dos[1]/(24*h*h)
    aplus=-(-TT[4]+16*TT[3]-30*TT[2]+16*TT[1]-TT[0])/(24*h*h)
    ss=[0,6];ll=[0,6];ix=np.ix_(ll,ss);
    print('FD exact nonlinear moving M1/M2, a2 discrepancy',np.max(abs((der1-MM1)[ix])),np.max(abs((der2-MM2)[ix])),abs(aplus[0,6]-LL2[0,6]))
   if hf:
    vals=[np.linalg.slogdet(np.eye(F[0].shape[0])+tau*f)[1] for f in Fa]
    fd=(-vals[0]+16*vals[1]-30*vals[2]+16*vals[3]-vals[4])/(12*.001**2)
    print('independently diagonalized moving-Q contact normalized',fd/(2*V),'difference',fd/(2*V)-contact/(2*V))

calc(6,3)
