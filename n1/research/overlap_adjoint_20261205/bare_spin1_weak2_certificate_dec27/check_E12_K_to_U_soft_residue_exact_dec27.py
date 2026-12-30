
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
from math import factorial
QI=QQ_I
def cv(x):
 x=complex(x);return QI(Fraction(x.real).limit_denominator(4096),Fraction(x.imag).limit_denominator(4096))
def arr(x):
 return np.vectorize(cv,otypes=[object])(x)
ii=cv(1j);one=cv(1);half=cv(.5);zero=cv(0)
GX=arr(G);CX=arr(C);CiX=arr(Ci);IX=arr(I);Z4=arr(np.zeros((4,4)));Z8=arr(np.zeros((8,8)))
def dual(v,d=None):
 v=np.array(v,dtype=object); d=np.zeros_like(v) if d is None else np.array(d,dtype=object)
 return (v,d)
def da(x,y):return (x[0]+y[0],x[1]+y[1])
def dn(x):return (-x[0],-x[1])
def ds(x,c):return tuple(np.multiply(np.asarray(z,dtype=object),np.asarray(c,dtype=object)) for z in x)
def dm(x,y):return (np.multiply(x[0],y[0]),np.multiply(x[0],y[1])+np.multiply(x[1],y[0]))
def dmm(x,y):return (x[0]@y[0],x[0]@y[1]+x[1]@y[0])
def dt(x):return (x[0].T,x[1].T)
def di(x):
 v=np.asarray(x[0],dtype=object).item();d=np.asarray(x[1],dtype=object).item();return dual(one/v,-d/(v*v))
def ddot(x,y):return (np.sum(x[0]*y[0]),np.sum(x[0]*y[1]+x[1]*y[0]))
def dcomp(x,i):return (x[0][i],x[1][i])
def dsum(xs,z):
 for x in xs:z=da(z,x)
 return z
def dvec(n,d=None):return dual(arr(n),arr(d) if d is not None else None)
def slash(p):return dsum([ds(dcomp(p,i),GX[i])for i in range(4)],dual(Z4))
# dcomp scalar dual times constant matrix via ds
def conv(a,b,M):
 out={}
 for i,x in a.items():
  for j,y in b.items():
   if i+j<=M:
    z=dm(x,y)
    out[i+j]=da(out[i+j],z) if i+j in out else z
 return out
PX=arr(P_X);PM=arr(P_mat.reshape(len(paths),4,4));ML=[arr(x)for x in midlists];TM=[arr(x)for x in termats]
def expseries(x,M):
 vals={0:dual(one)}
 for i in range(1,M+1):vals[i]=ds(dm(vals[i-1],x),one/cv(i))
 return vals
# direct homogeneous Lg using path records; all momenta dual, exact
def Lgh(p,ks,mu,c,deg):
 M=deg-len(ks)
 if M<0:return dual(Z4)
 out=dual(Z4)
 # precompute per gauge label per path coefficients at e=0..M
 gau=[]
 for k in ks:
  dat={}
  for n in range(M+1):
   zz=np.array([ddot(k,dual(mid))[0] for mid in ML[mu]],dtype=object)
   # k has no tau by construction
   vv=(zz**n)*(ii**n/cv(factorial(n)))
   dat[n]=(vv@TM[mu])*(-ii*cv(c))
  gau.append(dat)
 for j in range(len(paths)):
  if not any(bool(p0) for p0 in PM[j].flat):continue
  f=expseries(ds(ddot(p,dual(PX[j])),ii),M)
  for dat in gau:f=conv(f,{n:dual(v[j]) for n,v in dat.items()},M)
  out=da(out,ds(f.get(M,dual(zero)),PM[j]))
 return out
def Wv(deg,p,ks,mu,c):
 n=len(ks);cc=cv(c)
 if n==0:
  if deg==1:return ds(slash(p),ii)
  if deg==2:return ds(ddot(p,p),IX*half)
  if deg==3:return dsum([ds(dm(dm(dcomp(p,m),dcomp(p,m)),dcomp(p,m)),GX[m]*(-ii/cv(6)))for m in range(4)],dual(Z4))
 if n==1:
  t=da(dcomp(p,mu),ds(dcomp(ks[0],mu),half))
  if deg==1:return dual(GX[mu]*(-ii*cc))
  if deg==2:return ds(t,IX*(-cc))
  if deg==3:return ds(dm(t,t),GX[mu]*(ii*cc*half))
 if n==2:
  t=da(dcomp(p,mu),ds(da(dcomp(ks[0],mu),dcomp(ks[1],mu)),half))
  if deg==2:return dual(IX*(cc*cc))
  if deg==3:return ds(t,GX[mu]*(-ii*cc*cc))
 return dual(Z4)
def Wprod(degs,p,ks,mu,c):
 out=dual(Z4)
 for ix in it.product(range(len(degs)),repeat=len(ks)):
  subs=[[ks[i]for i,x in enumerate(ix)if x==j]for j in range(len(degs))]
  pp=p;mat=dual(IX)
  for j in reversed(range(len(degs))):
   m=Wv(degs[j],pp,subs[j],mu,c);mat=dmm(m,mat);pp=dsum(subs[j],pp)
  out=da(out,mat)
 return out
def Le_h(p,ks,mu,c,deg):
 if deg==1:mat=Wv(1,p,ks,mu,c)
 elif deg==3:mat=da(Wv(3,p,ks,mu,c),ds(dsum([Wprod((1,2),p,ks,mu,c),Wprod((2,1),p,ks,mu,c),Wprod((1,1,1),p,ks,mu,c)],dual(Z4)),half))
 else:return dual(Z4)
 a,b=Z4.copy(),Z4.copy();a[2:,0]=mat[0][0,2:]*(-cv(2)/cv(3));b[2:,0]=mat[1][0,2:]*(-cv(2)/cv(3))
 return (a,b)
def Bhom(r,s,ks,mu,deg):
 l1=Lgh(r,ks,mu,-1,deg);l2=dt(Lgh(s,ks,mu,1,deg));g=da(l1,dn(l2))
 e1=Le_h(r,ks,mu,-1,deg);e2=dt(Le_h(s,ks,mu,1,deg))
 x=da(da(g,dn(e1)),e2);y=da(g,dn(e1));z=da(g,e2)
 return tuple(np.block([[x[i],y[i]],[z[i],g[i]]]) for i in [0,1])
def psmm(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():
   k=i+j
   if -2<=k<=3:
    z=dmm(x,y);out[k]=da(out[k],z) if k in out else z
 return out
def dcat(a,b,axis):return tuple(np.concatenate([a[i],b[i]],axis=axis)for i in [0,1])
def Rlead(p):return ds(dm(slash(p),di(ddot(p,p))),-2*ii)
def D1small(pin,k,mu,c):
 d0=ds(Wv(1,pin,[k],mu,c),half);d1=ds(Wprod((1,1),pin,[k],mu,c),-one/cv(4));return {0:d0,1:d1}
def leftsmall(p,ks,mu):
 Dp=ds(slash(p),ii*half);J1=dmm(dmm(dual(CX),Dp),dual(CiX))
 J={0:dual(IX),1:J1}
 if not ks:return {0:dcat(dual(IX),dual(Z4),1),1:dcat(J1,dn(J1),1)}
 pin=da(p,dn(ks[0]));D=D1small(pin,ks[0],mu,1)
 Jc={i:dmm(x,dual(CX))for i,x in J.items()};R={-1:Rlead(pin),0:dual(IX)}
 S=psmm(psmm(Jc,D),R)
 return {i:dcat(dn(dmm(x,dual(CiX))),dual(Z4),1)for i,x in S.items()}
def rightsmall(q,ks,mu):
 assert not any(bool(x) for x in q[0].flat) and not any(bool(x) for x in q[1].flat)
 if not ks:return {0:dcat(dual(IX),dual(Z4),0)}
 p=ks[0];R={-1:Rlead(p),0:dual(IX)};D=D1small(q,p,mu,1);S=psmm(R,D)
 return {i:dcat(dn(x),dual(Z4),0)for i,x in S.items()}
def exactlead(n):
 p=dvec([0]*4,[0,0,0,1]);q=dvec([0]*4);k=dvec(n);kk=[k,dn(k)];out=zero;bad=[]
 for mu in range(4):
  for x,y in it.product(range(3),repeat=2):
   if x==y and x!=1:continue
   L,B,R=[[kk[i]for i,idx in enumerate([x,y])if idx==j]for j in range(3)]
   r=dsum(L,dn(p));s=dsum(R,dn(q))
   Bs={deg-len(B):Bhom(r,s,B,mu,deg)for deg in [1,2,3] if deg>=len(B)}
   # verify matched λλ leading powers, degree<3, for entire difference
   for e,z in Bs.items():
    if e+len(B)<3 and any(bool(a) for zz in z for a in zz[:4,:4].flat):bad.append((mu,x,y,e))
   res=psmm(psmm(leftsmall(p,L,mu),Bs),rightsmall(q,R,mu));out+=res.get(1,dual(Z4))[1][0,2]/ii
 assert not bad,bad
 return out
if False:
 for n in [[1,0,0,0],[0,0,0,1],[1,1,0,0],[1,0,0,1],[1,1,1,1]]:
  v=exactlead(n);print('exactlead',n,v,flush=True)

# Fast exact Lg homogeneous coefficients: integer path moments with common denominator.
P_SCALE=192
PNR=np.rint(P_mat.real*P_SCALE).astype(np.int64);PNI=np.rint(P_mat.imag*P_SCALE).astype(np.int64)
assert np.max(abs(PNR+1j*PNI-P_mat*P_SCALE))<1e-13
MID2=[np.rint(2*x).astype(np.int64)for x in midlists];TM2=[np.rint(2*x).astype(np.int64)for x in termats]
XX=np.rint(P_X).astype(np.int64)
def intvec(a):
 return np.array([int(z.x) if hasattr(z,'x') else int(z) for z in a],np.int64)
def Lgh(p,ks,mu,c,deg):
 e=deg-len(ks)
 if e<0:return dual(Z4)
 z0=XX@intvec(p[0]);z1=XX@intvec(p[1])
 A=[MID2[mu]@intvec(k[0]) for k in ks];num0=np.zeros(len(paths),np.int64);num1=num0.copy()
 for rr in it.product(range(e+1),repeat=len(ks)+1):
  if sum(rr)!=e:continue
  mult=factorial(e)//math.prod(factorial(r)for r in rr)*2**rr[0]
  for r,a in zip(rr[1:],A):mult=mult*((a**r)@TM2[mu])
  num0+=mult*z0**rr[0]
  if rr[0]:num1+=mult*rr[0]*z0**(rr[0]-1)*z1
 den=factorial(e)*2**(e+len(ks))*P_SCALE;phase=ii**e*(-ii*cv(c))**len(ks)
 def make(n):
  a=n@PNR;b=n@PNI
  return np.array([QI(Fraction(int(re),den),Fraction(int(im),den))*phase for re,im in zip(a,b)],dtype=object).reshape(4,4)
 return (make(num0),make(num1))

if __name__=='__main__':
 for m in [1,2,3]:
  ns=[]
  for pos in it.combinations(range(4),m):
   for signs in it.product([-1,1],repeat=m):
    n=[0]*4
    for j,s in zip(pos,signs):n[j]=s
    if m>1 and next(x for x in n if x)!=1:continue
    ns.append(n)
  su=zero
  for n in ns:su+=exactlead(n)
  avg=su/cv(len(ns));print('orbit',m,len(ns),avg,flush=True)
  assert avg==cv(Fraction(5,18)*(Fraction(1,m)-1))
