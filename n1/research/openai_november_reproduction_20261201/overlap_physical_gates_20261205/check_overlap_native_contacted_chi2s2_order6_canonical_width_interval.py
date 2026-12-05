import itertools,sys
from mpmath import iv
iv.dps=20
I=iv.eye(4); c=iv.j; S=iv.sqrt(3)/2; H=iv.mpf(1)/2
cs=[1,S,H,0,-H,-S,-1,-S,-H,0,H,S]
sn=[cs[(3-k)%12] for k in range(12)]
def kron(A,B):return iv.matrix([[A[u//2,v//2]*B[u%2,v%2] for v in range(4)] for u in range(4)])
sx=iv.matrix([[0,1],[1,0]]);sy=iv.matrix([[0,-c],[c,0]]);sz=iv.matrix([[1,0],[0,-1]])
g=[kron(sx,iv.eye(2)),kron(sy,iv.eye(2)),kron(sz,sx),kron(sz,sy)]
ch=g[0]*g[1]*g[2]*g[3]
def cj(x):return iv.mpc(x.real,-x.imag)
def dag(A):return iv.matrix([[cj(A[k,j]) for k in range(4)] for j in range(4)])
def tr(A):return sum(A[j,j] for j in range(4))
N=6; b=3; v=N**4
allr=list(itertools.product(range(3),repeat=4))
def bg(n):
 k=[2*x for x in n];k[3]+=1
 w=3-sum(cs[x] for x in k); s=sum((g[j]*sn[x] for j,x in enumerate(k)),iv.matrix(4));r=iv.sqrt(w*w+sum(sn[x]**2 for x in k))
 A=w*I+c*s;H0=ch*A
 return k,r,[ (I+e*H0/r)/2 for e in [1,-1]],I-c*s/(r+w)
def first(r,s,Es,Fs,A):
 return 2*(Es[0]*A*Fs[1]+Es[1]*A*Fs[0])/(r+s)
def second(r,s,Es,Fs,A,B,C):
 T=first(r,r,Es,Es,C)
 for i,j,k in itertools.product([0,1],repeat=3):
  pp=[q for f,q in zip([i,j,k],[r,s,r]) if f==0];mm=[q for f,q in zip([i,j,k],[r,s,r]) if f==1]
  if min(len(pp),len(mm))==0:continue
  w=-2/((pp[0]+mm[0])*(pp[1]+mm[0])) if len(pp)==2 else 2/((pp[0]+mm[0])*(pp[0]+mm[1]))
  T+=2*w*Es[i]*A*Fs[j]*B*Es[k]
 return T
from functools import lru_cache
@lru_cache(maxsize=None)
def fac(K,r,d):
 return sum((iv.mpc(cs[(K*x)%12],sn[(K*x)%12])*(c*x)**d for x in range(r)),iv.mpc(0))/r
def qc(k,d):return fac(k[0],b,d)*fac(k[1],b,0)*fac(k[2],b,0)*fac(k[3],b,0)
def index(n,d):return (n[0]%2,n[1]%2,n[2]%2,(n[3]+d)%2)
coarse=list(itertools.product(range(2),repeat=4))
F=[{k:iv.matrix(4) for k in coarse} for d in range(3)]
Z=[[[iv.matrix(4) for j in range(2)] for h in range(2)] for d in range(3)]
GS=iv.matrix(4)
raw=iv.mpc(0)
for s in itertools.product(range(N),range(N),range(N),range(N//2)):
 t=(*s[:3],s[3]+N//2); kp,r,E,G=bg(s);kq,h,Fq,H=bg(t)
 A=ch*(sn[kp[0]]*I+c*cs[kp[0]]*g[0]); B=dag(A)
 C=ch*(cs[kp[0]]*I-c*sn[kp[0]]*g[0])
 D1=ch*first(r,h,E,Fq,A)/2; E1=ch*first(h,r,Fq,E,B)/2
 D2=ch*second(r,h,E,Fq,A,B,C)/2;E2=ch*second(h,r,Fq,E,B,A,C)/2
 X=G*D1*H; Y=H*E1*G; ZZ=G*D1*H*E1
 raw+=tr(G*D2+H*E2-2*ZZ)
 GG=((G,H),(-X,-Y),(2*ZZ*G-G*D2*G, 2*Y*D1*H-H*E2*H))
 KK=(kp,kq); SS=(s,t)
 if s[:3]==(0,0,0):
  for K,k,g0,g2 in [(kp,s,G,GG[2][0]),(kq,t,H,GG[2][1])]:
   for jj,t0 in enumerate([1,4]):
    ph=iv.mpc(cs[(-K[3]*t0)%12],sn[(-K[3]*t0)%12])/iv.sqrt(6)
    for dd in range(3):Z[dd][(k[3]+dd)%2][jj]+=qc(K,dd)*ph*g0
    Z[2][k[3]%2][jj]+=qc(K,0)*ph*g2
   GS+=iv.mpc(cs[(-3*K[3])%12],sn[(-3*K[3])%12])*g0/6

 for d in range(3):
  for da in range(d+1):
   for dg in range(d-da+1):
    db=d-da-dg;mult=1 if d<2 or max(da,dg,db)==2 else 2
    for i in range(2):
     k=index(SS[i],da);j=i^(dg%2)
     assert index(SS[j],db)==(k[0],k[1],k[2],(k[3]+d)%2)
     F[d][k]+=mult*qc(KK[i],da)*cj(qc(KK[j],db))*GG[dg][i]
print('bare interval', raw/(2*v),flush=True)
for tau in [iv.mpf(1)]:
 U={}
 for k in coarse:
  R=F[0][k]-I
  vc=[(c*tr(h*R)/4).real for h in g] # R=-i gamma·v exactly; reality follows AP.
  U[k]=((1+tau)*I+c*tau*sum((h*t for h,t in zip(g,vc)),iv.matrix(4)))/((1+tau)**2+tau**2*sum(t*t for t in vc))
 contact=iv.mpc(0)
 for k in coarse:
  kk=(k[0],k[1],k[2],1-k[3])
  contact+=tr(tau*U[k]*F[2][k]-tau**2*U[k]*F[1][k]*U[kk]*F[1][kk])
 print('tau',tau,'contact',contact/(2*v),'total',(raw+contact)/(2*v),flush=True)

 cp=g[0]*g[2]
 def E(t,h):return (1 if t==0 else c*(-1)**h)/iv.sqrt(2)
 R1=[];R2=[]
 for h in range(2):
  k=(0,0,0,h);j=(0,0,0,1-h)
  R1.append(-tau*U[k]*F[1][k]*U[j])
  R2.append(2*tau**2*U[k]*F[1][k]*U[j]*F[1][j]*U[k]-tau*U[k]*F[2][k]*U[k])
 L2=-3*cp*sum((E(0,h)*cj(E(1,h))*R2[h] for h in range(2)),iv.matrix(4))/2
 C0=-cp*(GS-tau*sum((ch*dag(Z[0][h][0])*ch*U[(0,0,0,h)]*Z[0][h][1] for h in range(2)),iv.matrix(4)))
 M=[iv.matrix(2) for d in range(3)]
 for t,l in enumerate([0,2]):
  for j,f in enumerate([0,2]):
   D0=iv.matrix(4);D1=iv.matrix(4);D2=iv.matrix(4)
   for h in range(2):
    u=U[(0,0,0,h)]
    D0+=E(t,h)*u*Z[0][h][j]
    D1+=E(t,h)*(R1[h]*Z[0][1-h][j]+u*Z[1][h][j])
    D2+=E(t,h)*(R2[h]*Z[0][h][j]+2*R1[h]*Z[1][1-h][j]+u*Z[2][h][j])
   for d,s0 in enumerate([D0,D1/c,-D2/2]):M[d][t,j]=3*(cp*s0)[l,f]/iv.sqrt(3)
 def de(A):return A[0,0]*A[1,1]-A[0,1]*A[1,0]
 det0,det1=de(M[0]),de(M[1])
 p=M[0][0,0]*M[2][1,1]+M[2][0,0]*M[0][1,1]-M[0][0,1]*M[2][1,0]-M[2][0,1]*M[0][1,0]
 a2=L2[0,2];c0=C0[0,2]
 oo=(-64*a2*c0-80*det1+80*p+iv.mpf(80)/3*det0)/(64*v**3)
 dd=-det0*(-iv.mpf(1)/24-iv.mpf(1)/(96*v)+(raw+contact)/(4*v))/v**2
 print('a2',a2,'c0',c0,'det0',det0,'det1',det1,'polar',p)
 print('G4',-det0/(8*v*v),'operator',oo,'measure',dd,'G6',oo+dd)
