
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

from sympy import QQ_I
from fractions import Fraction
QI=QQ_I
def cv(x):
 if hasattr(x,'x') and hasattr(x,'y'):return x
 z=complex(x);return QI(Fraction(z.real).limit_denominator(4096),Fraction(z.imag).limit_denominator(4096))
nodes=[];intern={}
class N:
 __slots__=('i',)
 __array_priority__=1
 def __init__(self,i):self.i=i
 def __add__(self,o):
  if isinstance(o,np.ndarray):return NotImplemented
  return add(self,nt(o))
 def __radd__(self,o):return self+o
 def __neg__(self):return mul(nt(-1),self)
 def __sub__(self,o):
  if isinstance(o,np.ndarray):return NotImplemented
  return self+(-nt(o))
 def __rsub__(self,o):return nt(o)+(-self)
 def __mul__(self,o):
  if isinstance(o,np.ndarray):return NotImplemented
  return mul(self,nt(o))
 def __rmul__(self,o):return self*o
 def __truediv__(self,o):
  if isinstance(o,np.ndarray):return NotImplemented
  return self*inv(nt(o))
 def __rtruediv__(self,o):return nt(o)*inv(self)
 def __bool__(self):return self.i!=ZERO.i
def make(key):
 if key not in intern:intern[key]=len(nodes);nodes.append(key)
 return N(intern[key])
def nt(x):return x if isinstance(x,N)else make(('c',cv(x)))
def inp(name):return make(('i',name))
ZERO=nt(0);ONE=nt(1);NEG=nt(-1);II=nt(1j)
def add(a,b):
 if a.i==ZERO.i:return b
 if b.i==ZERO.i:return a
 aa,bb=nodes[a.i],nodes[b.i]
 if aa[0]==bb[0]=='c':return nt(aa[1]+bb[1])
 # exact cancellation a+(-a)
 if aa[0]=='m' and tuple(sorted([NEG.i,b.i]))==aa[1:]:return ZERO
 if bb[0]=='m' and tuple(sorted([NEG.i,a.i]))==bb[1:]:return ZERO
 return make(('a',*sorted([a.i,b.i])))
def mul(a,b):
 if a.i==ZERO.i or b.i==ZERO.i:return ZERO
 if a.i==ONE.i:return b
 if b.i==ONE.i:return a
 aa,bb=nodes[a.i],nodes[b.i]
 if aa[0]==bb[0]=='c':return nt(aa[1]*bb[1])
 return make(('m',*sorted([a.i,b.i])))
def inv(a):
 if nodes[a.i][0]=='c':return nt(1/nodes[a.i][1])
 return make(('v',a.i))
def ar(x):return np.vectorize(nt,otypes=[object])(x)
GN=ar(G);CN=ar(C);CiN=ar(Ci);IN=ar(I);ZN=ar(np.zeros((4,4)));ChN=ar(ch)
def dual(v,d=None):
 v=np.asarray(v,dtype=object);return (v,np.full(v.shape,ZERO,dtype=object)if d is None else np.asarray(d,dtype=object))
def da(a,b):return (a[0]+b[0],a[1]+b[1])
def dn(a):return (-a[0],-a[1])
def ds(a,c):return tuple(np.multiply(z,c)for z in a)
def dm(a,b):return (np.multiply(a[0],b[0]),np.multiply(a[0],b[1])+np.multiply(a[1],b[0]))
def dmm(a,b):return (a[0]@b[0],a[0]@b[1]+a[1]@b[0])
def scal(x):return x if isinstance(x,N)else np.asarray(x,dtype=object).item()
def dinv(a):
 i=inv(scal(a[0]));return dual(i,-i*i*scal(a[1]))
def dd(a,b):return dm(a,dinv(b))
def dt(a):return (a[0].T,a[1].T)
def dsum(xs,z):
 for x in xs:z=da(z,x)
 return z
def dcat(a,b,axis):return tuple(np.concatenate([a[i],b[i]],axis=axis)for i in [0,1])
s=[inp('s%d'%i)for i in range(4)];c=[inp('c%d'%i)for i in range(4)];sh=[inp('sh%d'%i)for i in range(4)];chh=[inp('ch%d'%i)for i in range(4)];w=inp('w')
mu_p=3
def sincos(a,b,mu,half=False):
 assert a in [-1,-.5,0,.5,1]
 if a==0:sn=ZERO;co=ONE
 elif abs(a)==1:sn=s[mu]*a;co=c[mu]
 else:sn=sh[mu]*(2*a);co=chh[mu]
 return dual(sn,b*co if mu==mu_p else ZERO),dual(co,-b*sn if mu==mu_p else ZERO)
def specD(a,b):
 sc=[sincos(a,b,mu)for mu in range(4)]
 m=da(dual(nt(3)),dn(dsum([y for x,y in sc],dual(ZERO))))
 v=dsum([ds(x,GN[mu])for mu,(x,y)in enumerate(sc)],dual(ZN))
 H=dmm(dual(ChN),da(ds(m,IN),ds(v,II)))
 if a==0:W=dual(ONE)
 else:
  W=dual(w,(scal(m[0])*scal(m[1])+sum(scal(x[0])*scal(x[1])for x,y in sc))/w)
 sg=dd(H,W);P=[ds(da(dual(IN),ds(sg,nt(si))),nt(.5))for si in [-1,1]]
 D=ds(da(dual(IN),dmm(dual(ChN),sg)),nt(.5))
 return m,v,W,P,D
def H1(a,b,g,mu,charge):
 sn,co=sincos(a+g/2,b,mu)
 return ds(dmm(dual(ChN),da(ds(co,GN[mu]),ds(sn,-II*IN))),-II*charge)
def D1(a,b,g,mu,charge):
 _,_,Wo,Po,_=specD(a+g,b);_,_,Wi,Pi,_=specD(a,b);V=H1(a,b,g,mu,charge)
 return dd(dmm(dual(ChN),da(dmm(dmm(Po[0],V),Pi[1]),dmm(dmm(Po[1],V),Pi[0]))),da(Wo,Wi))
def D2ord(a,b,g,l,mu,charge):
 E=[specD(a+g+l,b),specD(a+l,b),specD(a,b)];A=H1(a+l,b,g,mu,charge);B=H1(a,b,l,mu,charge);Y=dual(ZN)
 for r,x,t0 in it.product(range(2),repeat=3):
  inds=(r,x,t0)
  if r==x==t0:continue
  minor=1 if sum(inds)==1 else 0;j=inds.index(minor);u,v=[i for i in range(3)if i!=j]
  ee=[ds(E[i][2],nt(2*inds[i]-1))for i in range(3)]
  d=dd(dual(nt(2*(2*minor-1))),dm(da(ee[j],dn(ee[u])),da(ee[j],dn(ee[v]))))
  Y=da(Y,dm(d,dmm(dmm(dmm(dmm(E[0][3][r],A),E[1][3][x]),B),E[2][3][t0])))
 return ds(dmm(dual(ChN),Y),nt(.5))
def D2(a,b,g,l,mu,charge):
 Y=da(D2ord(a,b,g,l,mu,charge),D2ord(a,b,l,g,mu,charge))
 _,_,Wo,Po,_=specD(a+g+l,b);_,_,Wi,Pi,_=specD(a,b);sn,co=sincos(a+(g+l)/2,b,mu)
 V=dmm(dual(ChN),da(ds(co,IN),ds(sn,-II*GN[mu])))
 return da(Y,dd(dmm(dual(ChN),da(dmm(dmm(Po[0],V),Pi[1]),dmm(dmm(Po[1],V),Pi[0]))),da(Wo,Wi)))
def Djet(a,b,ks,mu,charge):
 if len(ks)==0:return specD(a,b)[4]
 if len(ks)==1:return D1(a,b,ks[0],mu,charge)
 return D2(a,b,ks[0],ks[1],mu,charge)
def R(a,b):
 assert a!=0
 m,v,W,P,D=specD(a,b)
 return da(dual(IN),dd(ds(v,-II),da(W,m)))
zplus=[chh[i]+II*sh[i]for i in range(4)];zminus=[chh[i]-II*sh[i]for i in range(4)]
def phase(x,a,b):
 f=ONE
 for i in range(4):
  n=int(round(2*x[i]*a));z=zplus[i]if n>=0 else zminus[i]
  for j in range(abs(n)):f=f*z
 return dual(f,II*b*x[mu_p]*f)
PN=[ar(x.reshape(4,4)) for x in P_mat]
def Lg(a,b,ks,mu,charge):
 out=dual(ZN)
 for j,(m,d,wt,x,terms) in enumerate(paths):
  if not np.any(P_mat[j]):continue
  f=phase(x,a,b)
  for k in ks:
   h=ZERO
   for (dd,mid),coef in terms.items():
    if dd==mu:h=h+coef*scal(phase(mid,k,0)[0])
   f=ds(f,-II*charge*h)
  out=da(out,ds(f,PN[j]))
 return out
def Le(a,b,ks,mu,charge):
 D=Djet(a,b,ks,mu,charge);out=[ZN.copy(),ZN.copy()]
 for r in [0,1]:
  out[r][2:,0]=np.multiply(D[r][0,2:],nt(-4/3))
 return tuple(out)
def Bjet(r,rb,s0,sb,ks,mu):
 g=da(Lg(r,rb,ks,mu,-1),dn(dt(Lg(s0,sb,ks,mu,1))))
 e1=Le(r,rb,ks,mu,-1);e2=dt(Le(s0,sb,ks,mu,1));x=da(da(g,dn(e1)),e2);y=da(g,dn(e1));z=da(g,e2)
 return tuple(np.block([[x[i],y[i]],[z[i],g[i]]])for i in [0,1])
JL0=dual(IN);JLchi0=dual(ZN);JRq=dual(IN,-II*GN[mu_p]*nt(.5));JRchiq=dual(ZN,-JRq[1])
def left(ks,mu):
 if not ks:return dcat(JL0,JLchi0,1)
 k=ks[0];A=dn(dmm(dmm(dmm(dmm(JL0,dual(CN)),D1(-k,0,k,mu,1)),R(-k,0)),dual(CiN)))
 return dcat(A,dual(ZN),1)
def right(ks,mu):
 if not ks:return dcat(JRq,JRchiq,0)
 k=ks[0];A=dn(dmm(dmm(R(k,-1),D1(0,-1,k,mu,1)),JRq))
 return dcat(A,dual(ZN),0)
def final():
 tot=ZERO
 for mu in range(4):
  for x,y in it.product(range(3),repeat=2):
   if x==y and x!=1:continue
   L,B,Rr=[[[1,-1][i]for i,idx in enumerate([x,y])if idx==j]for j in range(3)]
   mat=dmm(dmm(left(L,mu),Bjet(sum(L),0,sum(Rr),-1,B,mu)),right(Rr,mu))
   tot=tot+mat[1][0,2]
 return tot/(II*4*sum(x*x for x in sh))
def reachable(o):
 seen=set();stack=[o.i]
 while stack:
  i=stack.pop()
  if i in seen:continue
  seen.add(i);n=nodes[i]
  if n[0] in ['a','m','v']:stack.extend(n[1:])
 return sorted(seen)
def evdag(out,k):
 live=reachable(out);ref={i:0 for i in live}
 for i in live:
  n=nodes[i]
  if n[0] in ['a','m','v']:
   for j in n[1:]:ref[j]+=1
 inpvalues={}
 for i in range(4):
  for tag,f in [('s',np.sin),('c',np.cos),('sh',lambda x:np.sin(x/2)),('ch',lambda x:np.cos(x/2))]:inpvalues[tag+str(i)]=f(k[:,i])
 mm=3-np.cos(k).sum(1);inpvalues['w']=np.sqrt(mm*mm+(np.sin(k)**2).sum(1))
 val={}
 for i in live:
  n=nodes[i];op=n[0]
  if op=='c':val[i]=complex(float(n[1].x),float(n[1].y))
  elif op=='i':val[i]=inpvalues[n[1]]
  elif op=='a':val[i]=val[n[1]]+val[n[2]]
  elif op=='m':val[i]=val[n[1]]*val[n[2]]
  elif op=='v':val[i]=1/val[n[1]]
  if op in ['a','m','v']:
   for j in n[1:]:
    ref[j]-=1
    if ref[j]==0:del val[j]
 return val[out.i]



def H1m(a,b,g,gb,mu,charge):
 sn,co=sincos(a+g/2,b+gb/2,mu)
 return ds(dmm(dual(ChN),da(ds(co,GN[mu]),ds(sn,-II*IN))),-II*charge)
def D1m(a,b,g,gb,mu,charge):
 _,_,Wo,Po,_=specD(a+g,b+gb);_,_,Wi,Pi,_=specD(a,b);V=H1m(a,b,g,gb,mu,charge)
 return dd(dmm(dual(ChN),da(dmm(dmm(Po[0],V),Pi[1]),dmm(dmm(Po[1],V),Pi[0]))),da(Wo,Wi))
def D2m(a,b,g,gb,l,lb,nu,mu,ct,cb):
 E=[specD(a+g+l,b+gb+lb),specD(a+l,b+lb),specD(a,b)]
 A=H1m(a+l,b+lb,g,gb,nu,ct);B=H1m(a,b,l,lb,mu,cb);Y=dual(ZN)
 for rr,x,t0 in it.product(range(2),repeat=3):
  inds=(rr,x,t0)
  if rr==x==t0:continue
  minor=1 if sum(inds)==1 else 0;j=inds.index(minor);u,v=[i for i in range(3)if i!=j]
  ee=[ds(E[i][2],nt(2*inds[i]-1))for i in range(3)]
  d=dd(dual(nt(2*(2*minor-1))),dm(da(ee[j],dn(ee[u])),da(ee[j],dn(ee[v]))))
  Y=da(Y,dm(d,dmm(dmm(dmm(dmm(E[0][3][rr],A),E[1][3][x]),B),E[2][3][t0])))
 Y=ds(dmm(dual(ChN),Y),nt(.5))
 if nu==mu:
  sn,co=sincos(a+(g+l)/2,b+(gb+lb)/2,mu)
  V=ds(dmm(dual(ChN),da(ds(co,IN),ds(sn,-II*GN[mu]))),nt(ct*cb*.5))
  Wo,Po=E[0][2:4];Wi,Pi=E[2][2:4]
  Y=da(Y,dd(dmm(dual(ChN),da(dmm(dmm(Po[0],V),Pi[1]),dmm(dmm(Po[1],V),Pi[0]))),da(Wo,Wi)))
 return Y
FN=ar(Fspin)
def FM(k,mu):
 v=np.full((2,4),ZERO,dtype=object)
 for m,(a,b) in enumerate(planes):
  # k=±1, clover with half sin and cos. no external derivative.
  ca=chh[a];cb=chh[b];ha=2*k*sh[a];hb=2*k*sh[b]
  f=II*ca*cb*(ha*int(mu==b)-hb*int(mu==a))
  for b0 in range(2):
   v[b0,0]+=nt(2/3)*f*FN[m,b0,0]
   v[b0,b0]+=nt(1/3)*f*FN[m,0,0]
 return dual(v)
def exhalf(r,rb,s0,sb,ks,mu,ct):
 out=dual(ZN.copy())
 for i,kf in enumerate(ks):
  M=FM(kf,mu)
  kd=ks[1-i] if len(ks)==2 else None
  for nu in range(4):
   sr,cr=sincos(r/2,rb/2,nu)
   if kd is None:K=dm(ds(cr,nt(2)),D1m(s0,sb,r,rb,nu,ct))
   else:
    K=dm(ds(cr,nt(2)),D2m(s0,sb,r,rb,kd,0,nu,mu,ct,-ct))
    if nu==mu:K=da(K,dm(ds(sr,nt(ct)),D1m(s0,sb,r+kd,rb,nu,ct)))
   MK=dmm(M,K)
   for aa,bb in it.product(range(2),repeat=2):
    fac=nt(-up[aa,bb]/8)
    if not fac:continue
    for i0,j0 in it.product(range(2,4),range(2)):
     for j in [0,1]:out[j][i0,j0]+=fac*GN[nu,aa,i0]*MK[j][bb,j0]
 return out
def Bjet(r,rb,s0,sb,ks,mu):
 g=da(exhalf(r,rb,s0,sb,ks,mu,-1),dn(dt(exhalf(s0,sb,r,rb,ks,mu,1))))
 return tuple(np.block([[g[i],g[i]],[g[i],g[i]]])for i in [0,1])
JLp=dual(IN,scal(dual(II*nt(.5))[0])*CN@GN[mu_p]@CiN if False else (CN@GN[mu_p]@CiN)*(II*nt(.5)))
JLchip=dual(ZN,-JLp[1]);JR0=dual(IN);JRchi0=dual(ZN)
def left(ks,mu):
 if not ks:return dcat(JLp,JLchip,1)
 k=ks[0];A=dn(dmm(dmm(dmm(dmm(JLp,dual(CN)),D1(-k,1,k,mu,1)),R(-k,1)),dual(CiN)))
 return dcat(A,dual(ZN),1)
def right(ks,mu):
 if not ks:return dcat(JR0,JRchi0,0)
 k=ks[0];A=dn(dmm(dmm(R(k,0),D1(0,0,k,mu,1)),JR0))
 return dcat(A,dual(ZN),0)
def final():
 tot=ZERO
 for mu in range(4):
  for x,y in it.product(range(3),repeat=2):
   L,B,Rr=[[[1,-1][i]for i,idx in enumerate([x,y])if idx==j]for j in range(3)]
   if not B:continue
   mat=dmm(dmm(left(L,mu),Bjet(sum(L),-1,sum(Rr),0,B,mu)),right(Rr,mu))
   tot=tot+mat[1][0,2]
 return tot/(II*4*sum(x*x for x in sh))

def finalq():
 tot=ZERO
 JL0=dual(IN);JLchi0=dual(ZN);JRq=dual(IN,-II*GN[mu_p]*nt(.5));JRchiq=dual(ZN,-JRq[1])
 def Lq(ks,mu):
  if not ks:return dcat(JL0,JLchi0,1)
  k=ks[0];A=dn(dmm(dmm(dmm(dmm(JL0,dual(CN)),D1(-k,0,k,mu,1)),R(-k,0)),dual(CiN)))
  return dcat(A,dual(ZN),1)
 def Rq(ks,mu):
  if not ks:return dcat(JRq,JRchiq,0)
  k=ks[0];A=dn(dmm(dmm(R(k,-1),D1(0,-1,k,mu,1)),JRq))
  return dcat(A,dual(ZN),0)
 for mu in range(4):
  for x,y in it.product(range(3),repeat=2):
   L,B,Rr=[[[1,-1][i]for i,idx in enumerate([x,y])if idx==j]for j in range(3)]
   if not B:continue
   mat=dmm(dmm(Lq(L,mu),Bjet(sum(L),0,sum(Rr),-1,B,mu)),Rq(Rr,mu))
   tot=tot+mat[1][0,2]
 return tot/(II*4*sum(x*x for x in sh))
RR0=np.full((4,4),ZERO,dtype=object);RR0[1,2]=nt(.5);RR0[2,1]=nt(-.5);RR8=np.tile(RR0,(2,2))
def S8(a):
 S=-(R(a,0)[0]@CiN)
 return np.block([[S,ZN],[ZN,CiN]])
def dS8(a):
 S=S8(a);return S@RR8@S
def K8(a,k,mu):
 D=CN@D1(a,0,k,mu,1)[0];return np.block([[D,ZN],[ZN,ZN]])
def finalI():
 tot=ZERO;L0=np.concatenate([IN,ZN],axis=-1);R0=np.concatenate([IN,ZN],axis=-2)
 for mu in range(4):
  for x,y in it.product(range(3),repeat=2):
   L,B,Rr=[[[1,-1][i]for i,idx in enumerate([x,y])if idx==j]for j in range(3)]
   if len(B)!=1:continue
   mid=Bjet(sum(L),0,sum(Rr),0,B,mu)[0]
   if L:
    k=L[0];mat=L0@K8(-k,k,mu)@dS8(-k)@mid@R0
   else:
    k=Rr[0];mat=L0@mid@dS8(k)@K8(0,k,mu)@R0
   tot=tot+mat[0,2]
 return tot/(4*sum(x*x for x in sh))
from sympy.polys.rings import ring
RR,z0,z1,z2,z3,W,T,B,A=ring('z0,z1,z2,z3,W,T,B,A',QQ_I);zs=[z0,z1,z2,z3]
def mono(e):return RR.from_dict({tuple(e):QQ_I.one})
zmin=[mono([-1 if j==i else 0 for j in range(8)])for i in range(4)]
Wmin=mono([0,0,0,0,-1,0,0,0]);Tmin=mono([0,0,0,0,0,-1,0,0]);Bmin=mono([0,0,0,0,0,0,-1,0]);Amin=mono([0,0,0,0,0,0,0,-1])
ip=QQ_I(0,1);hp=QQ_I(Fraction(1,2),0)
d={'w':W}
for i in range(4):
 d['s'+str(i)]=(zs[i]*zs[i]-zmin[i]*zmin[i])/(2*ip)
 d['c'+str(i)]=(zs[i]*zs[i]+zmin[i]*zmin[i])*hp
 d['sh'+str(i)]=(zs[i]-zmin[i])/(2*ip)
 d['ch'+str(i)]=(zs[i]+zmin[i])*hp
a_poly=4*sum(d['sh'+str(i)]**2 for i in range(4));m_poly=3-sum(d['c'+str(i)]for i in range(4));b_poly=W+m_poly
den_lookup={}
for powers in it.product(range(4),repeat=4):
 if sum(powers)>3:continue
 pol=math.prod(x**n for x,n in zip([W,1+W,b_poly,a_poly],powers));iv=math.prod(x**n for x,n in zip([Wmin,Tmin,Bmin,Amin],powers))
 coef=pol[max(pol)]
 den_lookup[tuple(sorted((pol/coef).items()))]=iv*coef
def polynomial(out):
 live=reachable(out);ref={i:0 for i in live};val={};maxterms=0
 for i in live:
  n=nodes[i]
  if n[0] in ['a','m','v']:
   for j in n[1:]:ref[j]+=1
 for ind,i in enumerate(live):
  n=nodes[i];op=n[0]
  if op=='c':v=RR(n[1])
  elif op=='i':v=d[n[1]]
  elif op=='a':v=val[n[1]]+val[n[2]]
  elif op=='m':v=val[n[1]]*val[n[2]]
  else:
   q=val[n[1]]
   if len(q)==1 and next(iter(q))==(0,)*8:v=RR(1/next(iter(q.values())))
   else:
    qcoef=q[max(q)];normalized=q/qcoef
    v=den_lookup.get(tuple(sorted(normalized.items())))
    if v is None:print('unexpected inverse',q);raise RuntimeError
    v=v/qcoef
  val[i]=v;maxterms=max(maxterms,len(v))
  if op in ['a','m','v']:
   for j in n[1:]:
    ref[j]-=1
    if ref[j]==0:del val[j]
  if ind%1000==0:print('POLY',ind,len(live),'maxterms',maxterms,'live',len(val),flush=True)
 print('finalterms',len(val[out.i]),'maxterms',maxterms,flush=True)
 return val[out.i]
def symmetrize_poly(v):
 # Average over sign flips and all coordinate permutations, real part only.
 # Group Laurent exponents by sorted absolute tuple. Each orbit weight equal; coefficients real part.
 from collections import defaultdict
 out=defaultdict(lambda:QQ_I.zero)
 for exp,co in v.items():
  key=tuple(sorted(abs(x)for x in exp[:4]))+exp[4:]
  out[key]+=QQ_I(co.x,0)
 # sym orbit expansion to cos terms: signed invariance and period even exponents; all even.
 for key in out:
  if out[key]!=QQ_I.zero and any(n%2 for n in key[:4]):print('odd exponents',key,out[key]);raise RuntimeError
 # sum of exp orbit / #orbit = average over coordinate permutations of product cos(nθ)
 # where z=e^{ik/2}, exponent even n=2m -> Chebyshev T_m(cos k).
 from sympy.polys.rings import ring as rr
 RR2,c0,c1,c2,c3,w2,t2,b2,a2=rr('c0,c1,c2,c3,w,t,b,a',QQ_I);cs=[c0,c1,c2,c3]
 def power_var(i,e):return RR2.from_dict({tuple(e if j==i else 0 for j in range(8)):QQ_I.one})
 def cheb(x,n):
  if n==0:return RR2.one
  if n==1:return x
  y,z=RR2.one,x
  for j in range(2,n+1):y,z=z,2*x*z-y
  return z
 vv=RR2.zero;cache_sym={}
 for key,co in out.items():
  if co==QQ_I.zero:continue
  if key[:4] in cache_sym:sub,sz=cache_sym[key[:4]]
  else:
   ps=set(it.permutations(key[:4]));sub=RR2.zero
   for p in ps:
    a=RR2.one
    for j,n in enumerate(p):a*=cheb(cs[j],n//2)
    sub+=a
   sz=len(ps);cache_sym[key[:4]]=(sub,sz)
  mulp=RR2.from_dict({(0,0,0,0)+key[4:]:co/sz})
  vv+=sub*mulp
 print('sym cos terms',len(vv),flush=True)
 return vv

def compress_poly(v,label):
 import json,gzip,base64
 data=[[list(k),str(c.x),str(c.y)]for k,c in v.items()]
 x=base64.b64encode(gzip.compress(json.dumps(data,separators=(',',':')).encode())).decode()
 print(label,len(data),len(x),x,flush=True)
def elementary_reduce(v):
 # v: symmetric polynomial in four cosines, Laurent denominator exponents.
 # group all denominator exponent tuples and reduce each symmetric block exactly.
 from collections import defaultdict
 R4,c0,c1,c2,c3=ring('c0,c1,c2,c3',QQ_I);cc=[c0,c1,c2,c3]
 Es=[sum(math.prod(s)for s in it.combinations(cc,j))for j in range(1,5)]
 R8,x1,x2,x3,x4,w,t,b,a=ring('x1,x2,x3,x4,w,t,b,a',QQ_I)
 groups=defaultdict(dict)
 for ex,co in v.items():groups[ex[4:]][ex[:4]]=co
 out=R8.zero;pcache={}
 for idx,(de,co) in enumerate(groups.items()):
  pp=R4.from_dict(co)
  while pp:
   ex=max(pp);coef=pp[ex]
   assert tuple(sorted(ex,reverse=True))==ex,('nonsymmetric',ex)
   e=tuple(ex[j]-(ex[j+1] if j<3 else 0)for j in range(4))
   if e not in pcache:pcache[e]=math.prod(z**n for z,n in zip(Es,e))
   pp-=pcache[e]*coef
   out+=R8.from_dict({e+de:coef})
 print('elementary cos terms',len(out),flush=True)
 return out

def normalize(v):
 # Substitute elementary cosines in terms of A=Σhat², E2=2(w²−1), E3,E4.
 R4,A,e3,e4,w=ring('A,e3,e4,w',QQ_I)
 e2=2*(w*w-1)
 Es=[4-A/2,6-3*A/2+e2/4,4-3*A/2+e2/2-e3/8,1-A/2+e2/4-e3/8+e4/16]
 # common denom target W,T,B,A.
 mins=[min([0]+[e[j]for e in v])for j in range(4,8)];dw,dt,db,da=[-m for m in mins]
 fac=[w,w+1,w-1+A/2,A]
 num=R4.zero;cache={}
 for ex,c0 in v.items():
  if ex[:4] not in cache:cache[ex[:4]]=math.prod(z**n for z,n in zip(Es,ex[:4]))
  term=cache[ex[:4]]*c0
  for z,m,d in zip(fac,ex[4:],[dw,dt,db,da]):term*=z**(m+d)
  num+=term
 # cancel exact polynomial factors W,T,B,A if possible.
 den=[dw,dt,db,da]
 for j,z in enumerate(fac):
  while den[j]>0:
   q,r=divmod(num,z)
   if r:break
   num=q;den[j]-=1
 print('NUM den W,T,B,A',den,'terms',len(num),'poly',num,flush=True)
 print('NORMALIZED_TABLE',den,[(list(e),str(c0.x))for e,c0 in sorted(num.items())if c0],flush=True)
 return num,den


a=final();q=finalq();ii0=finalI();out=ii0+q-a;print('nodes/live',len(nodes),len(reachable(out)),flush=True)
v=polynomial(out);vv=symmetrize_poly(v);ee=elementary_reduce(vv);num,den=normalize(ee)
Ra,A3,E3,E4,w3,u3=ring('a,e3,e4,w,u',QQ_I)
raw=[[0,0,0,0,"2/9"],[0,0,0,1,"2/9"],[0,0,0,2,"-29/36"],[0,0,0,3,"-7/9"],[0,0,0,4,"35/36"],[0,0,0,5,"8/9"],[0,0,0,6,"-5/12"],[0,0,0,7,"-1/3"],[0,0,0,8,"1/36"],[0,0,1,2,"-25/144"],[0,0,1,3,"-5/144"],[0,0,1,4,"25/144"],[0,0,1,5,"5/144"],[0,1,0,0,"-1/48"],[0,1,0,1,"-1/48"],[0,1,0,2,"1/576"],[0,1,0,4,"5/288"],[0,1,0,5,"1/48"],[0,1,0,6,"1/576"],[0,1,1,2,"1/96"],[0,2,0,0,"-1/256"],[0,2,0,1,"-1/256"],[0,2,0,2,"-5/256"],[0,2,0,3,"-1/256"],[1,0,0,0,"-11/24"],[1,0,0,1,"-229/288"],[1,0,0,2,"-21/16"],[1,0,0,3,"343/288"],[1,0,0,4,"227/144"],[1,0,0,5,"-127/288"],[1,0,0,6,"25/144"],[1,0,0,7,"13/288"],[1,0,0,8,"1/48"],[1,0,1,1,"-19/576"],[1,0,1,2,"13/192"],[1,0,1,3,"67/576"],[1,0,1,4,"1/576"],[1,1,0,0,"13/192"],[1,1,0,1,"209/2304"],[1,1,0,2,"97/384"],[1,1,0,3,"67/576"],[1,1,0,4,"7/128"],[1,1,0,5,"1/768"],[1,1,1,1,"1/384"],[1,2,0,0,"1/512"],[1,2,0,1,"-1/512"],[1,2,0,2,"-1/1536"],[2,0,0,0,"19/64"],[2,0,0,1,"89/384"],[2,0,0,2,"179/144"],[2,0,0,3,"119/384"],[2,0,0,4,"-155/192"],[2,0,0,5,"133/1152"],[2,0,0,6,"-19/288"],[2,0,0,7,"11/1152"],[2,0,1,1,"7/576"],[2,0,1,2,"1/128"],[2,0,1,3,"-7/1152"],[2,1,0,0,"-17/384"],[2,1,0,1,"-17/2304"],[2,1,0,2,"-109/2304"],[2,1,0,3,"-7/2304"],[2,1,0,4,"-7/768"],[2,2,0,1,"-1/6144"],[3,0,0,0,"-83/1152"],[3,0,0,1,"23/576"],[3,0,0,2,"-35/128"],[3,0,0,3,"-151/576"],[3,0,0,4,"109/1152"],[3,0,0,5,"-1/36"],[3,0,0,6,"1/1152"],[3,0,1,1,"-5/4608"],[3,0,1,2,"1/1536"],[3,1,0,0,"1/128"],[3,1,0,1,"-1/1024"],[3,1,0,2,"1/1536"],[3,1,0,3,"-41/9216"],[4,0,0,0,"1/192"],[4,0,0,1,"-1/72"],[4,0,0,2,"1/64"],[4,0,0,3,"5/144"],[4,0,1,1,"1/3072"],[4,1,0,1,"-1/4608"],[4,1,0,2,"-1/1536"]]
p=Ra.from_dict({tuple(t[:-1])+ (0,):QQ_I(Fraction(t[-1]),0)for t in raw})
p-=2*w3**3*(w3+1)**3*(w3-1+A3/2)**2/3
po=Ra.zero
for e,c0 in p.items():
 a,c,d,w,u=e;po+=c0*A3**a*E3**c*E4**d*(1+u3)**w*u3**u
terms={}
for e,c0 in po.items():
 a,c,d,w,u=e;assert w==0
 aa=a+3*c+4*d+2*u-3
 assert aa>=0,(e,c0)
 ex=(aa,u,c,d,-3,-3-u,-2);terms[ex]=terms.get(ex,QQ_I.zero)+c0/2**u
print('RESIDUAL',[(list(e),str(c0.x))for e,c0 in sorted(terms.items())if c0])

assert den==[3,3,2,1]
assert [[*e,str(c.x)]for e,c in sorted(num.items())if c]==raw
assert [[*e,str(c.x)]for e,c in sorted(terms.items())if c]==[[0,0,0,0,-3,-3,-2,"-1/2"],[0,1,0,0,-3,-4,-2,"2/9"],[1,0,0,0,-3,-3,-2,"1/24"],[1,0,1,0,-3,-3,-2,"7/12"],[1,1,0,0,-3,-4,-2,"-8/3"],[1,2,0,0,-3,-5,-2,"-14/9"],[2,0,0,1,-3,-3,-2,"11/72"],[2,0,1,0,-3,-3,-2,"-1/9"],[2,1,0,0,-3,-4,-2,"-151/288"],[2,1,1,0,-3,-4,-2,"1/12"],[2,2,0,0,-3,-5,-2,"-113/36"],[3,0,0,1,-3,-3,-2,"1/72"],[3,0,1,0,-3,-3,-2,"7/2304"],[3,0,2,0,-3,-3,-2,"-1/32"],[3,1,0,0,-3,-4,-2,"35/576"],[3,1,0,1,-3,-4,-2,"5/24"],[3,1,1,0,-3,-4,-2,"337/576"],[3,2,0,0,-3,-5,-2,"-479/144"],[3,3,0,0,-3,-6,-2,"-137/36"],[4,0,0,1,-3,-3,-2,"-1/2304"],[4,0,1,0,-3,-3,-2,"-1/1152"],[4,0,1,1,-3,-3,-2,"1/96"],[4,0,2,0,-3,-3,-2,"-1/1536"],[4,1,0,1,-3,-4,-2,"11/48"],[4,1,1,0,-3,-4,-2,"-85/1152"],[4,2,0,0,-3,-5,-2,"-109/576"],[4,2,1,0,-3,-5,-2,"49/576"],[4,3,0,0,-3,-6,-2,"-1249/288"],[5,0,0,1,-3,-3,-2,"1/3072"],[5,0,1,1,-3,-3,-2,"1/384"],[5,0,2,0,-3,-3,-2,"-1/6144"],[5,1,0,1,-3,-4,-2,"11/2304"],[5,1,1,0,-3,-4,-2,"-5/768"],[5,1,2,0,-3,-4,-2,"-7/256"],[5,2,0,0,-3,-5,-2,"23/768"],[5,2,0,1,-3,-5,-2,"5/18"],[5,2,1,0,-3,-5,-2,"181/768"],[5,3,0,0,-3,-6,-2,"-53/32"],[5,4,0,0,-3,-7,-2,"-491/144"],[6,1,0,1,-3,-4,-2,"1/9216"],[6,1,1,0,-3,-4,-2,"-7/9216"],[6,1,1,1,-3,-4,-2,"1/96"],[6,1,2,0,-3,-4,-2,"-5/3072"],[6,2,0,1,-3,-5,-2,"41/384"],[6,2,1,0,-3,-5,-2,"-1/36"],[6,3,0,0,-3,-6,-2,"-83/4608"],[6,3,1,0,-3,-6,-2,"5/128"],[6,4,0,0,-3,-7,-2,"-2663/1152"],[7,1,0,1,-3,-4,-2,"1/6144"],[7,1,1,1,-3,-4,-2,"1/768"],[7,1,2,0,-3,-4,-2,"-1/12288"],[7,2,0,1,-3,-5,-2,"-1/384"],[7,2,1,0,-3,-5,-2,"-13/4096"],[7,2,2,0,-3,-5,-2,"-1/128"],[7,3,0,0,-3,-6,-2,"5/1152"],[7,3,0,1,-3,-6,-2,"145/1152"],[7,3,1,0,-3,-6,-2,"401/9216"],[7,4,0,0,-3,-7,-2,"-613/1536"],[7,5,0,0,-3,-8,-2,"-883/576"],[8,2,0,1,-3,-5,-2,"1/6144"],[8,2,1,0,-3,-5,-2,"-1/6144"],[8,2,1,1,-3,-5,-2,"1/384"],[8,2,2,0,-3,-5,-2,"-1/6144"],[8,3,0,1,-3,-6,-2,"71/4608"],[8,3,1,0,-3,-6,-2,"-91/18432"],[8,4,0,0,-3,-7,-2,"-1/512"],[8,4,1,0,-3,-7,-2,"85/9216"],[8,5,0,0,-3,-8,-2,"-2777/4608"],[9,3,0,1,-3,-6,-2,"-7/9216"],[9,3,1,0,-3,-6,-2,"-41/73728"],[9,3,2,0,-3,-6,-2,"-1/2048"],[9,4,0,1,-3,-7,-2,"25/1152"],[9,4,1,0,-3,-7,-2,"47/12288"],[9,5,0,0,-3,-8,-2,"-455/9216"],[9,6,0,0,-3,-9,-2,"-863/2304"],[10,4,0,1,-3,-7,-2,"1/9216"],[10,4,1,0,-3,-7,-2,"-7/12288"],[10,5,0,0,-3,-8,-2,"-13/18432"],[10,5,1,0,-3,-8,-2,"1/1024"],[10,6,0,0,-3,-9,-2,"-473/6144"],[11,5,0,1,-3,-8,-2,"5/4608"],[11,5,1,0,-3,-8,-2,"1/24576"],[11,6,0,0,-3,-9,-2,"-191/73728"],[11,7,0,0,-3,-10,-2,"-55/1152"],[12,6,0,0,-3,-9,-2,"1/73728"],[12,6,1,0,-3,-9,-2,"1/36864"],[12,7,0,0,-3,-10,-2,"-131/36864"],[13,7,0,0,-3,-10,-2,"11/147456"],[13,8,0,0,-3,-11,-2,"-23/9216"],[14,8,0,0,-3,-11,-2,"1/12288"]]
assert all(c.y==0 for c in num.values())
print('EXACT TABLE PASS')
