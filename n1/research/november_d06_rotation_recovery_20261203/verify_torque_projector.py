"""Exact algebra replay on the full Wilson spin/color space over F_101, not an ensemble estimate."""
import itertools as it
import numpy as np
P=101
ih=51
z=np.array([[1,0],[0,-1]]); x=np.array([[0,1],[1,0]]); y=np.array([[0,-10],[10,0]]); I=np.eye(2,dtype=int)
k=np.kron
ga=[k(x,I),k(y,I),k(z,x),k(z,y)]
C=ga[0]@ga[2]%P
assert all(np.all((u.T@C+C@u)%P==0) and np.array_equal(u@u%P,np.eye(4,dtype=int)) for u in ga)
L=(3,2,2,2); sites=list(it.product(*map(range,L))); n=len(sites)*12; eye=np.eye(n,dtype=int)
def sl(i):return slice(12*i,12*i+12)
AA=[]; KK=[]; adj=[]
f=np.repeat([(3*i*i+2*i+1)%P for i in range(len(sites))],12)
ep=np.repeat([(i*i+5*i+3)%P for i in range(len(sites))],12)
H=np.zeros((n,n),dtype=int); jm=H.copy()
for v in range(4):
  A=np.zeros_like(H); K=np.kron(np.eye(len(sites),dtype=int),k(ga[v],np.eye(3,dtype=int))); J=np.zeros_like(H); es=[]
  for i,pt in enumerate(sites):
    q=list(pt);q[v]=(q[v]+1)%L[v];j=sites.index(tuple(q))
    o=np.roll(np.eye(3,dtype=int),(3*i+v+i//3)%3,axis=0)@np.diag([(-1)**(i+v),(-1)**(i+v),1])
    if v==3 and pt[v]==L[v]-1:o=-o
    a=k((np.eye(4,dtype=int)-ga[v])*ih%P,o)%P
    b=k((np.eye(4,dtype=int)+ga[v])*ih%P,o.T)%P
    A[sl(i),sl(j)]+=a; A[sl(j),sl(i)]+=b
    K[sl(i),sl(j)]+=a; K[sl(j),sl(i)]-=b
    w=(f[12*i]-f[12*j])*(ep[12*i]+ep[12*j])*ih%P
    J[sl(i),sl(j)]+=w*a; J[sl(j),sl(i)]+=w*b
    es.append((i,j,a,b))
  A%=P;K%=P; c=np.kron(np.eye(len(sites),dtype=int),k(C,np.eye(3,dtype=int)))
  assert np.all((K.T@c+c@K)%P==0) and np.trace(K)%P==0
  ke=(ep[:,None]+ep[None,:])*K*ih%P
  assert np.all(((f[:,None]-f[None,:])*ke-J)%P==0)
  H+=A; AA.append(A); adj.append(es)
m=-pow(7,-1,P)%P
def inv(a):
 b=np.hstack([a%P,np.eye(len(a),dtype=int)])
 for i in range(len(a)):
  j=i+np.flatnonzero(b[i:,i])[0]; b[[i,j]]=b[[j,i]]
  b[i]=b[i]*pow(int(b[i,i]),-1,P)%P
  col=b[:,i].copy(); col[i]=0; b=(b-col[:,None]*b[i])%P
 return b[:,len(a):]
D=((m+4)*eye-H)%P; G=inv(D)
assert np.array_equal(G@D%P,eye)
def trm(B,A):return int((B*A.T).sum())*ih%P
nout=0
for xx in range(len(sites)):
 px=eye.copy();px[:12*xx]=0;px[12*xx+12:]=0
 bs=[]
 for es in adj:
  b=np.zeros_like(H)
  for i,j,a,c2 in es:
   if xx in (i,j):b[sl(i),sl(j)]+=a;b[sl(j),sl(i)]+=c2
  bs.append(b*ih%P)
 s=sum(bs)%P
 assert (trm(G,s)-(m+4)*trm(G,px)+6)%P==0
 for yy in range(len(sites)):
  gy=-G[:,sl(yy)]@G[sl(yy),:]%P
  assert (trm(gy,s)-(m+4)*trm(gy,px)-(xx==yy)*trm(G,px))%P==0
  nout+=1
print('full dimension',n,'nonconstant periodic SO(3) color links and temporal AP seam; four charge-skew generators and all mass contacts passed;',nout,'ordered connected endpoint tests incl. diagonal over F_101')
Bs=[]; qs=[]
for i in range(len(sites)):
 p=eye.copy();p[:12*i]=0;p[12*i+12:]=0
 Bs.append(((p.diagonal()[:,None]+p.diagonal()[None,:])*H*ih)%P);qs.append(p)
HG=H@G%P;GH=G@H%P;nd=0
for yy,b in enumerate(Bs):
 gb=-(G[:,sl(yy)]@HG[sl(yy),:]+GH[:,sl(yy)]@G[sl(yy),:])*ih%P
 gq=-G[:,sl(yy)]@G[sl(yy),:]%P
 near=0
 for xx,(px,bx) in enumerate(zip(qs,Bs)):
  ant=(px.diagonal()[:,None]+px.diagonal()[None,:])*b*ih%P
  bb=trm(gb,bx);qq=trm(gq,px)
  diff=(bb-(m+4)**2*qq)%P
  assert (diff-int(xx==yy)*(m+4)*trm(G,qs[yy])-trm(G,ant))%P==0
  if xx!=yy:near+=diff
  nd+=1
 assert (near-ih*((m+4)*trm(G,qs[yy])-6))%P==0
print('double Wilson-bond connected source versus true mass:',nd,'pairs and 24 equal-weight nearest shells checked')
