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
  F={d:np.zeros((nco**4*4,nco**4*4),complex) for d in range(3)}
  Fa=[np.zeros_like(F[0]) for z in hf]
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
    for hp,hq,ap,aq in itertools.product(range(2),repeat=4):
     Fa[iz][block(S[hp],ap),block(S[hq],aq)]+=qc[hp,ap]*np.conj(qc[hq,aq])*Gz[4*hp:4*hp+4,4*hq:4*hq+4]
   h=.001
   fd=(-(eval_pol(2*h)+eval_pol(-2*h))+16*(eval_pol(h)+eval_pol(-h))-30*eval_pol(0))/(12*h*h)
   dcur=np.trace(G@D2+Gq@D2q-2*G@D1@Gq@D1q).real
   dermax=max(dermax,abs(fd-dcur)); dbase+=fd
 print('N',N,'bare normalized g2 Pf',raw/(2*V),'direct diag normalized',dbase/(2*V) if N<=6 else '-', 'block FD err',dermax)
 if b:
  print('coarse identity residual',np.max(abs(F[0]+F[0].conj().T-2*np.eye(F[0].shape[0]))))
  for tau in [1/b,1/N]:
   U=np.linalg.inv(np.eye(F[0].shape[0])+tau*F[0]); contact=np.trace(U@(tau*F[2])-U@(tau*F[1])@U@(tau*F[1]))
   print('contact',b,tau,'normalized',contact/(2*V),'total',(contact+raw)/(2*V))
   if hf:
    vals=[np.linalg.slogdet(np.eye(F[0].shape[0])+tau*f)[1] for f in Fa]
    fd=(-vals[0]+16*vals[1]-30*vals[2]+16*vals[3]-vals[4])/(12*.001**2)
    print('independently diagonalized moving-Q contact normalized',fd/(2*V),'difference',fd/(2*V)-contact/(2*V))

for n in map(int,sys.argv[1:] or ['2','4','6','8','10','12']):calc(n,3 if n in [6,12] else None)
