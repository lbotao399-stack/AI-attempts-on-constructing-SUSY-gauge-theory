
import numpy as np, itertools as it,sys,math
from numpy import pi
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4,dtype=complex)
G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in sig]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);ep=np.array([[0,1],[-1,0.]])
C=np.block([[-ep,z],[z,ep]]);Ci=np.linalg.inv(C);up=np.linalg.inv(ep)
planes=list(it.combinations(range(4),2)); Fspin=np.array([(G[a]@G[b]@Ci)[:2,:2]for a,b in planes])
def spec(p):
 w=3-np.cos(p).sum(-1); sn=np.sin(p); A=w[...,None,None]*I+1j*np.einsum('...a,aij->...ij',sn,G); E=np.sqrt(w*w+(sn*sn).sum(-1)); H=ch@A; sg=H/E[...,None,None]
 return E,[(I-sg)/2,(I+sg)/2],(I+ch@sg)/2
def D0(p):return spec(p)[2]
def H1(pin,k,mu,c):
 t=pin[...,mu]+k[...,mu]/2
 return -1j*c*(ch@(np.cos(t)[...,None,None]*G[mu]-1j*np.sin(t)[...,None,None]*I))
def D1(pin,k,mu,c):
 eo,Po,_=spec(pin+k);ei,Pi,_=spec(pin); v=H1(pin,k,mu,c)
 return ch@(Po[0]@v@Pi[1]+Po[1]@v@Pi[0])/(eo+ei)[...,None,None]
def D2ord(pin,k,l,mu,c):
 E=[spec(pin+k+l),spec(pin+l),spec(pin)];a,b=H1(pin+l,k,mu,c),H1(pin,l,mu,c)
 Y=np.zeros_like(a)
 for r,s,t in it.product(range(2),repeat=3):
  inds=(r,s,t)
  if r==s==t:continue
  minor=1 if sum(inds)==1 else 0;j=inds.index(minor);u,v=[n for n in range(3) if n!=j]
  x=[(2*inds[n]-1)*E[n][0] for n in range(3)]
  d=2*(2*minor-1)/((x[j]-x[u])*(x[j]-x[v]))
  Y+=d[...,None,None]*(E[0][1][r]@a@E[1][1][s]@b@E[2][1][t])
 return ch@Y/2
def D2(pin,k,l,mu,c):
 Y=D2ord(pin,k,l,mu,c)+D2ord(pin,l,k,mu,c)
 eo,Po,_=spec(pin+k+l);ei,Pi,_=spec(pin)
 t=pin[...,mu]+(k[...,mu]+l[...,mu])/2
 v=c*c*(ch@(np.cos(t)[...,None,None]*I-1j*np.sin(t)[...,None,None]*G[mu]))
 return Y+ch@(Po[0]@v@Pi[1]+Po[1]@v@Pi[0])/(eo+ei)[...,None,None]
def Djet(pin,ks,mu,c):
 if len(ks)==0:return D0(pin)
 if len(ks)==1:return D1(pin,ks[0],mu,c)
 return D2(pin,ks[0],ks[1],mu,c)
# clover signed path records: (plane, sign of W vs W^-1, edge sign, endpoint spin, direction, list of prefix terms + half total + endpoint)
paths=[]
unit=np.eye(4)
for m,(a,b) in enumerate(planes):
 loops=[[(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]
 for loop in loops:
  for ws in [1,-1]:
   path=loop if ws==1 else [(d,-s)for d,s in loop[::-1]]
   x=np.zeros(4); edges=[]
   for d,sg in path:
    y=x+sg*unit[d]; start=x if sg==1 else y; mid=start+unit[d]/2
    edges.append((d,sg,start.copy(),mid.copy())); x=y
   for j,(d,sg,st,mid) in enumerate(edges):
    for endpoint in [0,1]:
     # phase -ic(prefix + min(0,sg) A_e - total/2 + endpoint A_e)
     terms={}
     for n,(dd,ss,st2,mid2) in enumerate(edges):
      coef=(ss if n<j else 0)+(min(0,sg)+endpoint if n==j else 0)-ss/2
      if abs(coef)>0:terms[(dd,tuple(mid2))]=terms.get((dd,tuple(mid2)),0)+coef
     spinx=st+endpoint*unit[d]
     paths.append((m,d,ws*sg/16,spinx,terms))
# L[a,b,c,k] for q_a f_bc with variation of a path in spin tangent components
# Qv=-G_{a,k}; Fspin coefficient
# projection -(eps^ab)/4 of K_{b00}, factor 1/3.
proj=np.zeros((6,4,4,4),complex)
for m,d in it.product(range(6),range(4)):
 for a,b in it.product(range(2),repeat=2):
  for kk in range(4):
   proj[m,d,kk,0]+=(-up[a,b]/12)*2*Fspin[m,b,0]*(-G[d,a,kk])
   proj[m,d,kk,b]+=(-up[a,b]/12)*Fspin[m,0,0]*(-G[d,a,kk])
def Lg(p,ks,mu,c):
 out=np.zeros((len(p),4,4),complex)
 for m,d,w,x,terms in paths:
  if not np.any(proj[m,d]):continue
  f=w*np.exp(1j*(p@x))
  for k in ks:
   h=0j
   for (dd,mid),coef in terms.items():
    if dd==mu:h=h+coef*np.exp(1j*(k@np.array(mid)))
   f=f*(-1j*c*h)
  out+=f[:,None,None]*proj[m,d]
 return out
def Le(p,ks,mu,c):
 # gauge spin1 = (2/3) E_0 X_0 and E_0=-2 D_{0,dot} lambda; total row derivative only tangent
 D=Djet(p,ks,mu,c); out=np.zeros_like(D);out[:,2:,0]=-4/3*D[:,0,2:]
 return out
def Bjet(r,s,ks,mu):
 # first slot charge- r, second charge+ s
 l1=Lg(r,ks,mu,-1);l2=Lg(s,ks,mu,1).transpose(0,2,1);g=l1-l2
 e1=Le(r,ks,mu,-1);e2=Le(s,ks,mu,1).transpose(0,2,1)
 # doubled λ,χ. EOM term differentiates tangent λ only; root ψ.
 return np.concatenate([np.concatenate([g-e1+e2,g-e1],axis=-1),np.concatenate([g+e2,g],axis=-1)],axis=-2)
# check leading B0 on independent λλ momenta
def check():
 p=np.array([[.001,0,0,0],[0,.001,0,0],[0,0,.001,0],[0,0,0,.001]])
 g=Lg(p,[],0,1);e=Le(p,[],0,1)
 print('tree Lg/Le',np.round(np.divide(g,e,out=np.zeros_like(g),where=abs(e)>1e-10)[abs(e)>1e-10],7))
 print('tree max diff',np.max(abs(g-e)))
 # raw constant gauge Ward L(p,A_const)=L(p-cA) for tangent charge c
 for d in range(4):
  eps0=1e-5;kp=[np.zeros_like(p)];dp=np.eye(4)[d]*eps0
  est=(Lg(p-dp,[],0,1)-Lg(p+dp,[],0,1))/(2*eps0)
  act=Lg(p,kp,d,1)
  print('const Ward',d,np.max(abs(est-act)))


# vectorize exact path phases and coefficient linear combinations
P_X=np.array([x for m,d,w,x,terms in paths])
P_mat=np.array([(w*proj[m,d]).reshape(-1)for m,d,w,x,terms in paths])
midlists=[];termats=[]
for mu in range(4):
 mids=sorted({mid for m,d,w,x,terms in paths for (dd,mid) in terms if dd==mu})
 midlists.append(np.array(mids));M=np.zeros((len(mids),len(paths)))
 for j,(m,d,w,x,terms) in enumerate(paths):
  for (dd,mid),c0 in terms.items():
   if dd==mu:M[mids.index(mid),j]=c0
 termats.append(M)
Lgslow=Lg
def Lg(p,ks,mu,c):
 f=np.exp(1j*(p@P_X.T))
 for k in ks:f*=(-1j*c)*(np.exp(1j*k@midlists[mu].T)@termats[mu])
 return (f@P_mat).reshape(-1,4,4)

def R0(p):
 D=D0(p)
 return np.linalg.inv(D)
def Rjet(out,ks,mu,c):
 if len(ks)==0:return R0(out)
 pin=out-sum(ks);Ro=R0(out);Ri=R0(pin)
 if len(ks)==1:return -Ro@D1(pin,ks[0],mu,c)@Ri
 k,l=ks
 return Ro@(D1(pin+l,k,mu,c)@R0(pin+l)@D1(pin,l,mu,c)+D1(pin+k,l,mu,c)@R0(pin+k)@D1(pin,k,mu,c)-D2(pin,k,l,mu,c))@Ri
def Sblocks(out,ks,mu):
 a=-Rjet(out,ks,mu,1)@Ci
 b=np.broadcast_to(Ci,a.shape) if not ks else np.zeros_like(a)
 return a,b
def Sleft(out,ks,mu):
 a,b=Sblocks(out,ks,mu);return np.concatenate([a,b],axis=-1)
def Sright(out,ks,mu):
 a,b=Sblocks(out,ks,mu);return np.concatenate([a,b],axis=-2)
def Spsi(out):
 a,b=Sblocks(out,[],0);return a+b
def val(pv,qv,N):
 # loop midpoint grid quadrature (not actual finite torus); exclude possible p+k=0 by choosing non-grid δ.
 grid=(np.array(list(it.product(range(N),repeat=4)))+.5)*2*pi/N-pi
 nc=len(grid); p=np.broadcast_to(pv,(nc,4)).copy();q=np.broadcast_to(qv,(nc,4)).copy()
 P=np.linalg.inv(Spsi(p));Q=np.linalg.inv(Spsi(-q))
 B0=Bjet(-p,-q,[],0);V0=Sleft(p,[],0)@B0@Sright(-q,[],0);W0=P@V0@Q
 v=np.zeros((nc,4,4),complex);dv=np.zeros_like(v)
 den=4*(np.sin(grid/2)**2).sum(-1)
 for mu in range(4):
  kk=[grid,-grid];temp=np.zeros_like(v); extL=np.zeros_like(v);extR=np.zeros_like(v)
  for x,y in it.product(range(3),repeat=2):
   subsets=[[kk[i]for i,idx in enumerate([x,y]) if idx==j]for j in range(3)]
   L,B,R=subsets
   r=sum(L)-p;s=sum(R)-q
   left=Sleft(p,L,mu);mid=Bjet(r,s,B,mu);right=Sright(s,R,mu)
   term=left@mid@right
   temp+=term
   if x==y==0:extL+=term
   if x==y==2:extR+=term
  # Add full amputation correction.
  amp=P@temp@Q
  selfL=-Rjet(p,kk,mu,1)@Ci;selfR=-Rjet(-q,kk,mu,1)@Ci
  corrected=amp-P@selfL@W0-W0@selfR@Q
  v+=corrected/den[:,None,None]/2
  dv+=(P@(temp-extL-extR)@Q)/den[:,None,None]/2
 # gauge color C_A=2 times fixed Cartan charge ± Abelian result, trace-average equivalence.
 return 2*v.mean(0),2*dv.mean(0),W0[0]
def run():
 for N in [4,6,8,10,12]:
  for delta in [.04,.02,.01]:
   pv=np.zeros(4);pv[3]=delta;qv=np.zeros(4);qv[2]=delta
   a,b,w=val(pv,qv,N);c,d,z=val(-pv,qv,N)
   # physical U coordinate first leg root p derivative, spin [0,2].
   u=(a[0,2]-c[0,2])/(2j*delta);uu=(b[0,2]-d[0,2])/(2j*delta)
   print('N',N,'delta',delta,'amputated derivative',u,'drop ext',uu,'tree derivative',(w[0,2]-z[0,2])/(2j*delta),flush=True)


def JL(p):return C@np.linalg.inv(I-D0(p))@Ci
def JLchi(p):return I-JL(p)
def JR(p):return np.linalg.inv(I-D0(p))
def JRchi(p):return I-JR(p)
def leftamp(p,ks,mu):
 if not ks:return np.concatenate([JL(p),JLchi(p)],axis=-1)
 assert len(ks)==1
 pin=p-ks[0];a=-JL(p)@C@D1(pin,ks[0],mu,1)@R0(pin)@Ci
 return np.concatenate([a,np.zeros_like(a)],axis=-1)
def rightamp(q,ks,mu):
 if not ks:return np.concatenate([JR(-q),JRchi(-q)],axis=-2)
 assert len(ks)==1
 s=ks[0]-q;a=-R0(s)@D1(-q,ks[0],mu,1)@JR(-q)
 return np.concatenate([a,np.zeros_like(a)],axis=-2)
def blockval(pv,qv,grid):
 nc=len(grid);p=np.broadcast_to(pv,(nc,4)).copy();q=np.broadcast_to(qv,(nc,4)).copy()
 v=np.zeros((nc,4,4),complex); den=4*(np.sin(grid/2)**2).sum(-1)
 for mu in range(4):
  kk=[grid,-grid];temp=np.zeros_like(v)
  # seven assignments: exclude both labels on same external leg
  for x,y in it.product(range(3),repeat=2):
   if x==y and x!=1:continue
   L,B,R=[[kk[i]for i,idx in enumerate([x,y]) if idx==j]for j in range(3)]
   r=sum(L)-p;s=sum(R)-q
   temp+=leftamp(p,L,mu)@Bjet(r,s,B,mu)@rightamp(q,R,mu)
  v+=temp/den[:,None,None] # /2 * CA=1
 return v
def redcalc(N,d=.001,mu=3,complexstep=False,batch=8192,shift=.5):
  grid=(np.array(list(it.product(range(N),repeat=4)))+shift)*2*pi/N-pi
  if shift==0: grid=grid[np.linalg.norm(grid,axis=1)>1e-12]
  spin=int(np.argmax(abs(G[mu,0,2:]))+2); den=1j*G[mu,0,spin]
  step=d*(1j if complexstep else 1)
  p=np.zeros(4,dtype=complex);p[mu]=step;q=np.zeros(4,dtype=complex)
  su=0j; sq=0.;minv=100;maxv=-100
  for j in range(0,len(grid),batch):
   g=grid[j:j+batch]
   u=(blockval(p,q,g)[:,0,spin]-blockval(-p,q,g)[:,0,spin])/(2*step*den)
   su+=u.sum();sq+=sum(abs(u)**2);minv=min(minv,u.real.min());maxv=max(maxv,u.real.max())
  return su/N**4, minv,maxv,sq/N**4


def D2mixed(pin,k,l,nu,mu,ct,cb):
 E=[spec(pin+k+l),spec(pin+l),spec(pin)];a,b=H1(pin+l,k,nu,ct),H1(pin,l,mu,cb)
 Y=np.zeros_like(a)
 for rs in it.product(range(2),repeat=3):
  if rs[0]==rs[1]==rs[2]:continue
  minor=1 if sum(rs)==1 else 0;j=rs.index(minor);u,v=[i for i in range(3)if i!=j]
  xx=[(2*rs[d]-1)*E[d][0]for d in range(3)]
  dd=2*(2*minor-1)/((xx[j]-xx[u])*(xx[j]-xx[v]))
  Y+=dd[...,None,None]*(E[0][1][rs[0]]@a@E[1][1][rs[1]]@b@E[2][1][rs[2]])
 # Same-edge seagull half belongs to tangent-left color order, included separately by caller.
 if nu==mu:
  eo,Po,_=spec(pin+k+l);ei,Pi,_=spec(pin);t=pin[...,mu]+(k[...,mu]+l[...,mu])/2
  v=ct*cb*ch@(np.cos(t)[...,None,None]*I-1j*np.sin(t)[...,None,None]*G[mu])/2
  Y2=ch@(Po[0]@v@Pi[1]+Po[1]@v@Pi[0])/(eo+ei)[...,None,None]
 else:Y2=0.
 return ch@Y/2+Y2
def fsource(k,mu):
 kh=2*np.sin(k/2);cs=np.cos(k/2)
 fl=np.array([1j*cs[:,a]*cs[:,b]*(kh[:,a]*int(mu==b)-kh[:,b]*int(mu==a))for a,b in planes]).T
 fs=np.einsum('nm,mab->nab',fl,Fspin)
 M=np.zeros((len(k),2,4),complex)
 for b in range(2):
  M[:,b,0]+=2*fs[:,b,0]/3;M[:,b,b]+=fs[:,0,0]/3
 return M
def exhalf(r,s,ks,mu,ct):
 # r tangent endpoint, s input spin; gauge Cartan F at one ks, plus optional other background.
 out=np.zeros((len(r),4,4),complex)
 if not ks:return out
 for inds in range(len(ks)):
  kf=ks[inds]; M=fsource(kf,mu)
  kd=ks[1-inds] if len(ks)==2 else None
  for nu in range(4):
   if kd is None:
    K=2*np.cos(r[:,nu]/2)[:,None,None]*D1(s,r,nu,ct)
   else:
    K=2*np.cos(r[:,nu]/2)[:,None,None]*D2mixed(s,r,kd,nu,mu,ct,-ct)
    if nu==mu:K+=ct*np.sin(r[:,nu]/2)[:,None,None]*D1(s,r+kd,nu,ct)
   MK=M@K
   # relative raw trace U source amplitude: +g²/2 physical extra, after common g² extraction.
   out+=np.einsum('ab,ai,nbj->nij',-up/4,G[nu,:2],MK)/2
 # only q_F charge -1 channel survives: two opposite chiral slots (r tangent minus)
 out[:,:2,:]=0;out[:,:,2:]=0
 return out
def Bjet(r,s,ks,mu):
 # charged color r minus, s plus; tangent generators act from input opposite charged to neutral F.
 g=exhalf(r,s,ks,mu,-1)-exhalf(s,r,ks,mu,+1).transpose(0,2,1)
 return np.concatenate([np.concatenate([g,g],axis=-1),np.concatenate([g,g],axis=-1)],axis=-2)
def S8(k):
 S=-R0(k)@Ci;chi=np.broadcast_to(Ci,S.shape);zero=np.zeros_like(S)
 return np.concatenate([np.concatenate([S,zero],axis=-1),np.concatenate([zero,chi],axis=-1)],axis=-2)
rr=np.zeros((4,4),complex);rr[1,2]=.5;rr[2,1]=-.5;RR=np.tile(rr,(2,2))
def dS8(k): 
 s=S8(k);return s@RR@s
def K8(p,k,mu):
 D=C@D1(p,k,mu,1);z=np.zeros_like(D)
 return np.concatenate([np.concatenate([D,z],axis=-1),np.concatenate([z,z],axis=-1)],axis=-2)
def dl(p,ks,mu):
 k=ks[0];pin=p-k
 j=np.concatenate([JL(p),JLchi(p)],axis=-1)
 return j@K8(pin,k,mu)@dS8(pin)
def dr(q,ks,mu):
 k=ks[0];pin=-q;out=pin+k
 j=np.concatenate([JR(pin),JRchi(pin)],axis=-2)
 return dS8(out)@K8(pin,k,mu)@j
def DR(k):
 p=np.zeros_like(k);q=np.zeros_like(k)
 den=4*(np.sin(k/2)**2).sum(-1)
 v=np.zeros((len(k),4,4),complex)
 for mu in range(4):
  kk=[k,-k]
  for x,y in it.product(range(3),repeat=2):
   if x==y:continue
   L,B,R=[[kk[i]for i,idx in enumerate([x,y]) if idx==j]for j in range(3)]
   r=sum(L)-p;s=sum(R)-q
   mid=Bjet(r,s,B,mu)
   if L:v+=dl(p,L,mu)@mid@rightamp(q,R,mu)
   if R:v+=leftamp(p,L,mu)@mid@dr(q,R,mu)
 return v[:,0,2]/den

def qcalc(N,d=.0002,batch=1024):
 grid=(np.array(list(it.product(range(N),repeat=4)))+.5)*2*pi/N-pi
 p=np.zeros(4);q=np.zeros(4);q[3]=d
 su=0j
 for j in range(0,len(grid),batch):
  g=grid[j:j+batch];su+=(blockval(p,q,g)[:,0,2]-blockval(p,-q,g)[:,0,2]).sum()/(2j*d)
 return su/N**4
for N in [4,6,8]:
 grid=(np.array(list(it.product(range(N),repeat=4)))+.5)*2*pi/N-pi
 a=sum(DR(grid[i:i+512]).sum()for i in range(0,len(grid),512))/N**4
 p1=redcalc(N,d=.0002,mu=3,batch=512)[0]
 q1=qcalc(N)
 print('Hspin overlap I',N,a,'p',p1,'q',q1,'I+q-p',a+q1-p1,flush=True)
