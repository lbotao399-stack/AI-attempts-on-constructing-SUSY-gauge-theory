
import numpy as np, itertools as it,sys,math
from numpy import pi
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4,dtype=complex)
G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in sig]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);ep=np.array([[0,1],[-1,0.]])
C=np.block([[-ep,z],[z,ep]]);Ci=np.linalg.inv(C);up=np.linalg.inv(ep)
planes=list(it.combinations(range(4),2)); Fspin=np.array([(G[a]@G[b]@Ci)[:2,:2]for a,b in planes])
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
 if False:
  sn,co=sincos(a+(g+l)/2,b+(gb+lb)/2,mu)
  V=ds(dmm(dual(ChN),da(ds(co,IN),ds(sn,-II*GN[mu]))),nt(ct*cb*.5))
  Wo,Po=E[0][2:4];Wi,Pi=E[2][2:4]
  Y=da(Y,dd(dmm(dual(ChN),da(dmm(dmm(Po[0],V),Pi[1]),dmm(dmm(Po[1],V),Pi[0]))),da(Wo,Wi)))
 return Y

from functools import lru_cache
@lru_cache(None)
def sp1(p,k,mu):return np.multiply(D1m(p,0,k,0,mu,1)[0],II)
@lru_cache(None)
def ordsp2(p,k,l,mu,nu):return -D2m(p,0,k,0,l,0,mu,nu,1,1)[0]
@lru_cache(None)
def spseag(p,k,l,mu):
 E=[specD(p+k+l,0),specD(p,0)];Wo,Po=E[0][2:4];Wi,Pi=E[1][2:4];sn,co=sincos(p+(k+l)/2,0,mu)
 V=dn(dmm(dual(ChN),da(ds(co,IN),ds(sn,-II*GN[mu]))))
 return dd(dmm(dual(ChN),da(dmm(dmm(Po[0],V),Pi[1]),dmm(dmm(Po[1],V),Pi[0]))),da(Wo,Wi))[0]
def flinear(k):return np.array([[II*chh[a]*chh[b]*(2*k*sh[a]*int(dd==b)-2*k*sh[b]*int(dd==a))for dd in range(4)]for a,b in planes],dtype=object)
def eps3(a,b,c):
 if len({a,b,c})<3:return 0
 return 1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)]else -1
AD=np.array([[[eps3(a,c,b)for c in range(3)]for b in range(3)]for a in range(3)],complex)
def gidx(mu,a):return 3*mu+a
def sidx(si,a,chi0=0):return 12+12*chi0+3*si+a
def blank():return np.full((36,36),ZERO,dtype=object)
def cov(k):
 C0=blank();den=4*sum(x*x for x in sh)
 for i in range(12):C0[i,i]=1/den
 C0[12:24,12:24]=np.kron(-R(k,0)[0]@CiN,ar(np.eye(3)))
 C0[24:,24:]=np.kron(CiN,ar(np.eye(3)))
 return C0
def K0_half(k,b):
 f=np.array([sum(ar(Fspin[m])*flinear(k)[m,mu] for m in range(6))for mu in range(4)],dtype=object)
 v=np.full((4,4),ZERO,dtype=object)
 for mu in range(4):
  v[mu,0]+=2*f[mu,b,0]/3
  v[mu,b]+=f[mu,0,0]/3
 return (+.5j)*v # Tr=-1/2; X=-i psi
def K0(k,b):
 M=blank()
 for eta,kk in [(-1,-k),(1,k)]:
  ma=K0_half(kk,b)
  for mu,si,c in it.product(range(4),range(2),range(3)):
   for chi0 in [0,1]:
    g=gidx(mu,c);s=sidx(si,c,chi0)
    if eta==1:M[s,g]+=ma[mu,si]
    else:M[g,s]+=ma[mu,si]
 return M
dotv=2
EXT=[(0,2),(dotv,2)] # color3 fixed
def V1(k,e):
 M=blank();si,c=EXT[e];p=0
 for mu in range(4):
  for sign in [-1,1]:
   kg=sign*k;d=C@sp1(-kg,kg,mu)
   for a,t,r in it.product(range(3),range(4),range(3)):
    v=d[si,t]*AD[a,c,r]
    if sign==1:M[sidx(t,r),gidx(mu,a)]+=v
    else:M[gidx(mu,a),sidx(t,r)]+=v
 return M
def signmask(order,masks):
 seq=[]
 for i in order:seq.extend(masks[i])
 return (-1)**sum(x>y for j,x in enumerate(seq)for y in seq[j+1:])
def cyc(M,masks,C0):
 n=len(M);m=sum(len(x)%2 for x in masks);sg=(-1)**(m*(m-1)//2)
 AC=[x@C0 for x in M];v=0j
 for pm in it.permutations(range(1,n)):
  order=[0]+list(pm);p=AC[0]
  for i in pm:p=p@AC[i]
  v+=.5*sg*signmask(order,masks)*(np.trace(p[:12,:12])-np.trace(p[12:,12:]))
 return v

def rbranch(rem):
 if rem==dotv:return [(1,-.25j)] # delete plus, remaining dotted
 if rem==1:return [(dotv,+.25j)] # delete dotted, remaining plus
 return []
def JR1s(k,aa,e):
 M=blank();es,ec=EXT[e];cache={}
 for pi0 in [0,1,-1]:
  for pj0 in [0,1,-1]:
   if abs(pi0+pj0)>1:continue
   for nu in range(4):cache[pi0,pj0,nu]=sp1(pj0*k,pi0*k,nu)*2*(ONE if pi0==0 else chh[nu])
 for ex in range(3):
  rest=[i for i in range(3)if i!=ex]
  for ss in [(-1,1),(1,-1)]:
   mom=[0,0,0];mom[rest[0]]=ss[0];mom[rest[1]]=ss[1]
   for si,sj,ca,cb in it.product(range(4),range(4),range(3),range(3)):
    spin=[es]*3;color=[ec]*3
    spin[rest[0]]=si;spin[rest[1]]=sj;color[rest[0]]=ca;color[rest[1]]=cb
    if sum(1 if x<2 else -1 for x in spin)%4!=3:continue
    i,j,l=spin;co,cj,cl=color;fc=AD[co,cl,cj]
    if fc==0:continue
    v=sum(fac*G[nu,aa,i]*cache[mom[0],mom[1],nu][d,j]*fc for d,fac in rbranch(l)for nu in range(4))
    v*=(-1)**ex*(1 if ss[0]==-1 else -1)
    if v==0:continue
    ins=[rest[ss.index(-1)],rest[ss.index(1)]]
    for t,u in it.product([0,1],repeat=2):M[sidx(spin[ins[0]],color[ins[0]],t),sidx(spin[ins[1]],color[ins[1]],u)]+=v
 return M
def JR2s(k,aa):
 M=blank();cache={};cache2={}
 for pi0,pj0 in it.product([0,1,-1],repeat=2):
  if abs(pi0+pj0)>1:continue
  for nu in range(4):cache[pi0,pj0,nu]=sp1(pj0*k,pi0*k,nu)
 def DD(pj0,pi0,pg,nu,mu):
  key=pj0,pi0,pg,nu,mu
  if key not in cache2:
   p=pj0*k;r=pi0*k;q=pg*k
   cache2[key]=(ordsp2(p,r,q,nu,mu),ordsp2(p,q,r,mu,nu),spseag(p,r,q,nu)if nu==mu else None)
  return cache2[key]
 for ins in range(3):
  rest=[j for j in range(3)if j!=ins]
  for perm in [(0,1),(1,0)]:
   for sg in [-1,1]:
    mom=[0,0,0];mom[ins]=sg
    for si,c,mu,bg in it.product(range(4),range(3),range(4),range(3)):
     spin=[0,0,0];color=[0,0,0];spin[ins]=si;color[ins]=c
     for j,e in zip(rest,perm):spin[j],color[j]=EXT[e]
     if sum(1 if x<2 else -1 for x in spin)%4!=3:continue
     i,j,l=spin;co,cj,cl=color;v=0j
     for d,fac in rbranch(l):
      for nu in range(4):
       if G[nu,aa,i]==0:continue
       u,w,z=DD(mom[1],mom[0],-sg,nu,mu)
       AB=AD[co]@AD[bg];BA=AD[bg]@AD[co]
       vv=u[d,j]*AB[cl,cj]+w[d,j]*BA[cl,cj]+(z[d,j]*(AB+BA)[cl,cj]/2 if z is not None else 0)
       vv*=2*(ONE if mom[0]==0 else chh[nu])
       if nu==mu:
        # endpoint color Lie bracket [background,tangent].
        vv+=1j*(mom[0]*sh[nu])*sum(eps3(bg,co,a)*AD[a,cl,cj]for a in range(3))*cache[mom[0]-sg,mom[1],nu][d,j]
       v+=fac*G[nu,aa,i]*vv
     v*=(-1)**(2-ins)*(1 if perm==(0,1)else -1)
     if v==0:continue
     for t in [0,1]:
      a=sidx(si,c,t);b0=gidx(mu,bg)
      if sg==-1:M[a,b0]+=v
      else:M[b0,a]+=v
 return M
def evalKJR(k):
 C0=cov(k);v1=[V1(k,e)for e in range(2)];tot=np.full(2,ZERO,dtype=object)
 for a,b in [(0,1),(1,0)]:
  w=-up[a,b]/4;kk=K0(k,b);jj2=JR2s(k,a)
  tot[0]+=w*cyc([kk,jj2],[[0],[1,2,3]],C0)
  jj1=[JR1s(k,a,e)for e in range(2)]
  for e in range(2):
   f=1-e;tot[1]+=w*cyc([kk,jj1[e],v1[f]],[[0],[1,e+2],[f+2]],C0)
 return 2*tot

v=evalKJR(1);out=sum(v);print('nodes/live',len(nodes),len(reachable(out)),flush=True)
for n in [2,4,6,8,12]:
 kk=(np.array(list(it.product(range(n),repeat=4)))+.5)*2*pi/n-pi
 print(n,[evdag(x,kk).mean() for x in v],evdag(out,kk).mean(),flush=True)
