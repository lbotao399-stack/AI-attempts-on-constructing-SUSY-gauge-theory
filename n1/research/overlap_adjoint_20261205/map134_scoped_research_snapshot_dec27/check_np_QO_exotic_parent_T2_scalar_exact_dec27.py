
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

def eps3(a,b,c):
 if len({a,b,c})<3:return 0
 return 1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)]else -1
AD=np.array([[[eps3(a,c,b)for c in range(3)]for b in range(3)]for a in range(3)],complex)
def sp1(p,k,mu):return D1(p[None,:],k[None,:],mu,1)[0]*1j
def ordsp2(p,k,l,mu,nu):
 # D2ord divided by (-i)^2 to remove color prefactors; distinct mu/nu
 E=[spec((p+k+l)[None,:]),spec((p+l)[None,:]),spec(p[None,:])]
 a=H1((p+l)[None,:],k[None,:],mu,1)[0]*1j
 b=H1(p[None,:],l[None,:],nu,1)[0]*1j
 Y=np.zeros((4,4),complex)
 for rs in it.product(range(2),repeat=3):
  if rs[0]==rs[1]==rs[2]:continue
  minor=1 if sum(rs)==1 else 0;j=rs.index(minor);u,v=[x for x in range(3)if x!=j]
  xx=[(2*rs[d]-1)*E[d][0][0]for d in range(3)]
  dd=2*(2*minor-1)/((xx[j]-xx[u])*(xx[j]-xx[v]))
  Y+=dd*(E[0][1][rs[0]][0]@a@E[1][1][rs[1]][0]@b@E[2][1][rs[2]][0])
 return ch@Y/2
def spseag(p,k,l,mu):
 eo,Po,_=spec((p+k+l)[None,:]);ei,Pi,_=spec(p[None,:]);t=p[mu]+(k[mu]+l[mu])/2
 v= -ch@(np.cos(t)*I-1j*np.sin(t)*G[mu]) # color sym AD products, c² removed
 return ch@(Po[0][0]@v@Pi[1][0]+Po[1][0]@v@Pi[0][0])/(eo[0]+ei[0])

from functools import lru_cache
Tgen=-.5j*sig
unit=np.eye(4)
def edges(ds):
 x=np.zeros(4);out=[]
 for d,s in ds:
  y=x+s*unit[d];out.append((d,s,x.copy(),y.copy(),(x+y)/2));x=y
 return out
cl=[]
for m,(a,b) in enumerate(planes):
 for loop in [[(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]:
  for ws in [1,-1]:
   ds=loop if ws==1 else [(d,-s)for d,s in loop[::-1]]
   cl.append((m,ws/8,edges(ds)))
wil=[edges([(a,1),(b,1),(a,-1),(b,-1)])for a,b in planes]
@lru_cache(None)
def colorprod(colors):
 p=e2
 for c in colors:p=p@Tgen[c]
 return -2*np.einsum('aij,ji->a',Tgen,p)
@lru_cache(None)
def colortrace(colors):
 p=e2
 for c in colors:p=p@Tgen[c]
 return np.trace(p)
@lru_cache(None)
def assignments(dirs,edirs):
 # gauge labelled insertion order with nondecreasing edge indices.
 n=len(dirs);out=[]
 for pm in it.permutations(range(n)):
  for js in it.combinations_with_replacement(range(4),n):
   if any(dirs[r]!=edirs[j]for r,j in zip(pm,js)):continue
   div=math.prod(math.factorial(js.count(i))for i in set(js))
   out.append((pm,js,1/div))
 return out
@lru_cache(None)
def frecord(dirs,colors):
 rec={}
 for m,w,ed in cl:
  for pm,js,fac in assignments(dirs,tuple(x[0]for x in ed)):
   co=colorprod(tuple(colors[r]for r in pm))
   if np.max(abs(co))<1e-14:continue
   pos=[0]*len(dirs)
   for r,j in zip(pm,js):pos[r]=tuple(ed[j][4])
   key=tuple(pos)
   if key not in rec:rec[key]=np.zeros((6,3),complex)
   rec[key][m]+=w*fac*math.prod(ed[j][1]for j in js)*co
 if not rec:return np.empty((0,len(dirs),4)),np.empty((0,6,3),complex)
 return np.array(list(rec)),np.array(list(rec.values()))
@lru_cache(None)
def lrecord(dirs,colors,sc):
 rec={}
 for m,w,ed in cl:
  for pm,js,fac in assignments(dirs,tuple(x[0]for x in ed)):
   pos=[0]*len(dirs)
   for r,j in zip(pm,js):pos[r]=tuple(ed[j][4])
   weight=w*fac*math.prod(ed[j][1]for j in js)
   for e in range(4):
    d,s,x,y,mid=ed[e]
    for side,sp in [(0,x),(1,y)]:
     # tangent before or after all ordinary factors in edge e
     j0=sum(j<e or (side and j==e) for j in js)
     co=colorprod(tuple(colors[r]for r in pm[:j0])+(sc,)+tuple(colors[r]for r in pm[j0:]))
     if np.max(abs(co))<1e-14:continue
     key=tuple(pos)+(tuple(sp),)
     if key not in rec:rec[key]=np.zeros((6,4,3),complex)
     rec[key][m,d]+=(-.5*s)*weight*co
 return np.array(list(rec)),np.array(list(rec.values()))
@lru_cache(None)
def wrecord(dirs,colors):
 rec={}
 for ed in wil:
  for pm,js,fac in assignments(dirs,tuple(x[0]for x in ed)):
   co=2*colortrace(tuple(colors[r]for r in pm))
   if abs(co)<1e-14:continue
   pos=[0]*len(dirs)
   for r,j in zip(pm,js):pos[r]=tuple(ed[j][4])
   key=tuple(pos);rec[key]=rec.get(key,0)+fac*math.prod(ed[j][1]for j in js)*co
 return np.array(list(rec)),np.array(list(rec.values()))
def momkey(p):return tuple(float(x)for x in p)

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



# Taylor coefficients in P=epsilon e4 through ordinary order epsilon².
def cj(a):
 a=ar(a);return np.stack([a,np.full(a.shape,ZERO,dtype=object),np.full(a.shape,ZERO,dtype=object)])
def jm(a,b):return np.stack([sum(a[i]*b[n-i]for i in range(n+1))for n in range(3)])
def jmm(a,b):return np.stack([sum(a[i]@b[n-i]for i in range(n+1))for n in range(3)])
def ji(a):
 b0=1/a[0];b1=-a[1]*b0*b0;b2=-(a[2]*b0+a[1]*b1)*b0;return np.stack([b0,b1,b2])
def jd(a,b):return jm(a,ji(b))
def jscale(a,b):return np.asarray(a)*b
def jsqrtW(a,W0):
 b0=W0;b1=a[1]/(2*b0);b2=(a[2]-b1*b1)/(2*b0);return np.array([b0,b1,b2],dtype=object)
ss=[inp('s%d'%i)for i in range(4)];cc=[inp('c%d'%i)for i in range(4)];sh=[inp('sh%d'%i)for i in range(4)];chh=[inp('ch%d'%i)for i in range(4)];ww=inp('w')
def jsc(a,b,mu):
 assert a in [-1,-.5,0,.5,1],(a,b,mu)
 if a==0:s=ZERO;c=ONE
 elif abs(a)==1:s=ss[mu]*a;c=cc[mu]
 else:s=sh[mu]*(2*a);c=chh[mu]
 q=b*kext[mu]
 return np.array([s,q*c,-q*q*s/2],dtype=object),np.array([c,-q*s,-q*q*c/2],dtype=object)
def jexpand(a):return a[...,None,None]
def jsm(a,M):return a[:,None,None]*M
@lru_cache(None)
def specJ(a,b):
 ss=np.array([jsc(a,b,mu)[0]for mu in range(4)]).T
 cc=np.array([jsc(a,b,mu)[1]for mu in range(4)]).T
 m=cj(3)-cc.sum(1);snG=sum(ss[:,i,None,None]*GN[i] for i in range(4))
 V=jsqrtW(jm(m,m)+sum(jm(ss[:,i],ss[:,i])for i in range(4)),ONE if a==0 else ww)
 A=jsm(m,IN)+II*snG;H=ChN@A;sg=jd(H,V[:,None,None]);P=[(cj(IN)-sg)/2,(cj(IN)+sg)/2];D=(cj(IN)+ChN@sg)/2
 return V,P,D,m,snG
def H1J(a,b,c,d,mu):
 ss,co=jsc(a+c/2,b+d/2,mu)
 return ChN@(jsm(co,GN[mu])-II*jsm(ss,IN))
@lru_cache(None)
def sp1J(a,b,c,d,mu):
 Wo,Po,_,_,_=specJ(a+c,b+d);Wi,Pi,_,_,_=specJ(a,b);V=H1J(a,b,c,d,mu)
 Y=jmm(jmm(Po[0],V),Pi[1])+jmm(jmm(Po[1],V),Pi[0])
 return jd(ChN@Y,(Wo+Wi)[:,None,None])
@lru_cache(None)
def ordsp2J(a,b,c,d,e,f,mu,nu):
 E=[specJ(a+c+e,b+d+f),specJ(a+e,b+f),specJ(a,b)]
 A=H1J(a+e,b+f,c,d,mu);B=H1J(a,b,e,f,nu);Y=cj(np.zeros((4,4)))
 for ss in it.product(range(2),repeat=3):
  if ss[0]==ss[1]==ss[2]:continue
  minor=1 if sum(ss)==1 else 0;j=ss.index(minor);u,v=[i for i in range(3)if i!=j]
  ee=[(2*ss[i]-1)*E[i][0]for i in range(3)]
  co=jd(cj(2*(2*minor-1)),jm(ee[j]-ee[u],ee[j]-ee[v]))
  Y+=jm(co[:,None,None],jmm(jmm(jmm(jmm(E[0][1][ss[0]],A),E[1][1][ss[1]]),B),E[2][1][ss[2]]))
 return ChN@Y/2
@lru_cache(None)
def seagJ(a,b,c,d,e,f,mu):
 Wo,Po,_,_,_=specJ(a+c+e,b+d+f);Wi,Pi,_,_,_=specJ(a,b)
 ss,co=jsc(a+(c+e)/2,b+(d+f)/2,mu);V=-ChN@(jsm(co,IN)-II*jsm(ss,GN[mu]))
 Y=jmm(jmm(Po[0],V),Pi[1])+jmm(jmm(Po[1],V),Pi[0])
 return jd(ChN@Y,(Wo+Wi)[:,None,None])
def phaseJ(pos,ps):
 if len(pos)==0:return np.empty((3,0),dtype=object)
 a=np.array([x[0]for x in ps]);b=np.array([x[1]for x in ps]);out=[]
 for xx in pos:
  n=np.rint(2*(a@xx)).astype(int);f=ONE
  for j in range(4):
   z=chh[j]+II*sh[j]*int(np.sign(n[j]))
   for r in range(abs(n[j])):f=f*z
  d=b@xx@kext;out.append([f,II*nt(d)*f,-nt(d*d/2)*f])
 return np.array(out,dtype=object).T
FN=ar(Fspin)
@lru_cache(None)
def FJ(gauges):
 pos,coef=frecord(tuple(g[2]for g in gauges),tuple(g[3]for g in gauges))
 if len(pos)==0:return cj(np.zeros((2,2,3),complex))
 phase=phaseJ(pos,[g[:2]for g in gauges]);ff=(phase@ar(coef.reshape(len(coef),-1))).reshape(3,6,3)
 return sum(FN[m][None,:,:,None]*ff[:,m,None,None,:]for m in range(6))
@lru_cache(None)
def LJ(gauges,p,sc):
 pos,coef=lrecord(tuple(g[2]for g in gauges),tuple(g[3]for g in gauges),sc)
 if len(pos)==0:return cj(np.zeros((2,2,2,4,3),complex))
 phase=phaseJ(pos,[g[:2]for g in gauges]+[p]);ll=(phase@ar(coef.reshape(len(coef),-1))).reshape(3,6,4,3)
 return sum(FN[m][None,None,:,:,None,None]*GN[d,:2,:][None,:,None,None,:,None]*ll[:,m,d,None,None,None,None,:]for m in range(6)for d in range(4))
@lru_cache(None)
def DJ(gauges,p,sc):
 a,b=p;n=len(gauges)
 if n==0:
  out=np.full((3,4,4,3),ZERO,dtype=object);out[:,:,:,sc]=specJ(a,b)[2];return out
 if n==1:
  c,d,mu,ca=gauges[0];return sp1J(a,b,c,d,mu)[:,:,:,None]*AD[ca,:,sc][None,None,None,:]
 (c,d,mu,ca),(e,f,nu,cb)=gauges;AB=AD[ca]@AD[cb];BA=AD[cb]@AD[ca]
 out=ordsp2J(a,b,c,d,e,f,mu,nu)[:,:,:,None]*ar(AB[:,sc])+ordsp2J(a,b,e,f,c,d,nu,mu)[:,:,:,None]*ar(BA[:,sc])
 if mu==nu:out+=seagJ(a,b,c,d,e,f,mu)[:,:,:,None]*ar((AB+BA)[:,sc])/2
 return out
@lru_cache(None)
def sourceJ(gauges,p,sc):
 n=len(gauges);dr=cj(np.zeros(4));ec=cj(np.zeros(4))
 for mask in range(1,1<<n):
  fs=tuple(gauges[j]for j in range(n)if mask>>j&1);ls=tuple(gauges[j]for j in range(n)if not(mask>>j&1))
  F=FJ(fs);L=LJ(ls,p,sc);D=DJ(ls,p,sc)
  for a,b in it.product(range(2),repeat=2):
   v=nt(up[a,b]/10);dr+=v*(jmm(L[:,a,0,0],F[:,b,0,:,None]).squeeze(-1)+jmm(L[:,a,b,0],F[:,0,0,:,None]).squeeze(-1))
  ec+=jmm(D[:,0],F[:,0,0,:,None]).squeeze(-1)
 ans=-II*(dr-ec);ans[:,:2]=ZERO
 return ans
@lru_cache(None)
def WVJ(gauges):
 pos,coef=wrecord(tuple(g[2]for g in gauges),tuple(g[3]for g in gauges))
 if len(pos)==0:return cj(0)
 return phaseJ(pos,[g[:2]for g in gauges])@ar(coef)
def gidx(m,c):return 3*m+c
def sidx(si,c,u=0):return 12+12*u+3*si+c
def blank():return np.full((3,36,36),ZERO,dtype=object)
@lru_cache(None)
def covJ(a,b):
 den=4*sum(jm(jsc(a/2,b/2,mu)[0],jsc(a/2,b/2,mu)[0])for mu in range(4));M=blank()
 M[:,:12,:12]=ji(den)[:,None,None]*np.eye(12)
 W,P,D,m,snG=specJ(a,b);R0=cj(IN)-II*jd(snG,(W+m)[:,None,None]);S=-R0@CiN
 for j in range(3):M[j,12:24,12:24]=np.kron(S[j],ar(np.eye(3)))
 M[0,24:,24:]=np.kron(CiN,ar(np.eye(3)));return M
@lru_cache(None)
def force_record(dirs,colors,sc):
 rec={}
 for ed in wil:
  for pm,js,fac in assignments(dirs,tuple(x[0]for x in ed)):
   pos=[0]*len(dirs)
   for r,j in zip(pm,js):pos[r]=ed[j][4]
   weight=fac*math.prod(ed[j][1]for j in js)
   for e in range(4):
    d,s,x,y,mid=ed[e]
    for side,sp in [(0,x),(1,y)]:
     j0=sum(j<e or (side and j==e) for j in js)
     co=colortrace(tuple(colors[r]for r in pm[:j0])+(sc,)+tuple(colors[r]for r in pm[j0:]))
     if abs(co)<1e-14:continue
     key=tuple(tuple(pp-sp)for pp in pos)
     if key not in rec:rec[key]=np.zeros(4,complex)
     rec[key][d]+=(-s)*weight*co
 if not rec:return np.empty((0,len(dirs),4)),np.empty((0,4),complex)
 return np.array(list(rec)),np.array(list(rec.values()))
@lru_cache(None)
def forceJ(gs,sc):
 pos,coef=force_record(tuple(g[2]for g in gs),tuple(g[3]for g in gs),sc)
 if len(pos)==0:return cj(np.zeros(4))
 return phaseJ(pos,[g[:2]for g in gs])@ar(coef)
GA=ar(np.array([G[a]@G[b]for a,b in planes]))
@lru_cache(None)
def FcJ(gs):
 pos,coef=frecord(tuple(g[2]for g in gs),tuple(g[3]for g in gs))
 if len(pos)==0:return cj(np.zeros((6,3)))
 return (phaseJ(pos,[g[:2]for g in gs])@ar(coef.reshape(len(coef),-1))).reshape(3,6,3)
@lru_cache(None)
def rawBJ(gs,p,sc,a):
 n=len(gs);ans=cj(np.zeros(4))
 for mask in range(1,1<<n):
  fs=tuple(gs[j]for j in range(n)if mask>>j&1);ls=tuple(gs[j]for j in range(n)if not(mask>>j&1))
  F=FcJ(fs);D=DJ(ls,p,sc)
  for m,d in it.product(range(6),range(3)):
   ans+=2*jm(F[:,m,d,None],(GA[m]@D[:,:,:,d])[:,a,:])
 ans+=sum(forceJ(gs,sc)[:,mu,None]*GN[mu,a,:][None,:]for mu in range(4))
 # minus original divergence of S, total momentum P_B
 F=FcJ(gs)[:,:,sc]
 for mu in range(4):
  sn,_=jsc(0,pB,mu)
  ans-=1j*jm(sn[:,None],sum(F[:,m,None]*(GA[m]@G[mu])[a,:][None,:] for m in range(6)))
 ans*=-1j;ans[:,:2]=ZERO
 return ans

def bigjmm(A,B):
 # sparsity-aware exact Taylor matrix multiply
 n=A.shape[1];m=B.shape[2]
 aa=[[[(k,A[i,r,k])for k in range(A.shape[2])if A[i,r,k]]for r in range(n)]for i in range(3)]
 bb=[[[(c,B[i,k,c])for c in range(m)if B[i,k,c]]for k in range(B.shape[1])]for i in range(3)]
 out=np.full((3,n,m),ZERO,dtype=object)
 for t in range(3):
  for i in range(t+1):
   for r,row in enumerate(aa[i]):
    for k,a in row:
     for c,b in bb[t-i][k]:out[t,r,c]=out[t,r,c]+a*b
 return out
# Exotic parent V1: O_j indices count minus spin; K_j idem.
terms=[(0,1,-.2),(1,0,.2),(2,3,.6),(3,2,-.2),(4,1,-.4)]
def Fcomp(F,j):return F[:,0,0,:] if j==0 else F[:,0,1,:] if j==1 else F[:,1,1,:]
@lru_cache(None)
def rawOJ3(gs,j):
 n=len(gs);ans=cj(0)
 for mask in range(1,(1<<n)-1):
  fs=tuple(gs[i]for i in range(n)if mask>>i&1);ls=tuple(gs[i]for i in range(n)if not(mask>>i&1));F=FJ(fs);H=FJ(ls)
  for u in range(3):
   v=j-u
   if 0<=v<3:
    x=Fcomp(F,u);y=Fcomp(H,v);w=math.comb(2,u)*math.comb(2,v)/math.comb(4,j)
    ans-=.5*w*sum(jm(x[:,c],y[:,c])for c in range(3))
 return ans
@lru_cache(None)
def rawKJ3(gs,sc,j):
 F=FJ(gs);out=cj(np.zeros(4))
 for u in range(3):
  v=j-u
  if 0<=v<2:out[:,v]+=.5j*(math.comb(2,u)/math.comb(3,j))*Fcomp(F,u)[:,sc]
 return out
def extgs(ids):return tuple((0,1,gdirs[i],2)for i in ids)
@lru_cache(None)
def Bmat3(r,s,ids):
 M=blank();gg=extgs(ids)
 for mu,c,d in it.product(range(4),range(3),range(3)):
  v=rawBJ((r+(mu,c),)+gg,s,d,0);w=rawBJ((s+(mu,c),)+gg,r,d,0)
  for si,u in it.product(range(2,4),[0,1]):
   M[:,gidx(mu,c),sidx(si,d,u)]=v[:,si];M[:,sidx(si,d,u),gidx(mu,c)]=w[:,si]
 return M
@lru_cache(None)
def Omat3(r,s,ids,j):
 M=blank();gg=extgs(ids)
 for mu,nu,c,d in it.product(range(4),range(4),range(3),range(3)):
  M[:,gidx(mu,c),gidx(nu,d)]=rawOJ3((r+(mu,c),s+(nu,d))+gg,j)
 return M
@lru_cache(None)
def Kmat3(r,s,ids,j):
 M=blank();gg=extgs(ids)
 for mu,c,d in it.product(range(4),range(3),range(3)):
  v=rawKJ3((r+(mu,c),)+gg,d,j);w=rawKJ3((s+(mu,c),)+gg,d,j)
  for si,u in it.product(range(2),[0,1]):
   M[:,gidx(mu,c),sidx(si,d,u)]=v[:,si];M[:,sidx(si,d,u),gidx(mu,c)]=w[:,si]
 return M
@lru_cache(None)
def Vmat3(r,s,ids):
 M=blank();gg=extgs(ids)
 for mu,nu,c,d in it.product(range(4),range(4),range(3),range(3)):
  M[:,gidx(mu,c),gidx(nu,d)]=WVJ((r+(mu,c),s+(nu,d))+gg)
 for d in range(3):
  Dtmp=DJ(gg,s,d);v=np.stack([CN@Dtmp[:,:,:,cc] for cc in range(3)],axis=-1)
  for a,si,t in it.product(range(3),range(4),range(4)):
   M[:,sidx(si,a),sidx(t,d)]=v[:,si,t,a]
 return M
# source B,O,K; notation extra gauge j per vertex
shifts=dict(B=0,O=0,K=2,V=0)
variants=[]
for i in range(3):
 arity=[0]*3;arity[i]=2;variants.append(tuple(arity))
for i,j in it.combinations(range(3),2):
 arity=[0]*3;arity[i]=arity[j]=1;variants.append(tuple(arity))
for i in range(3):
 arity=[0]*3;arity[i]=1;variants.append(tuple(arity+[1]))
variants.extend([(0,0,0,2),(0,0,0,1,1)])
def extalloc(arity):
 slots=[i for i,v in enumerate(arity)for _ in range(v)]
 assert len(slots)==2
 if slots[0]==slots[1]:
  ids=[()for _ in arity];ids[slots[0]]=(0,1);return [ids]
 res=[]
 for x,y in [(0,1),(1,0)]:
  ids=[()for _ in arity];ids[slots[0]]=(x,);ids[slots[1]]=(y,);res.append(ids)
 return res
def cyc3(arity,oj,kj):
 n=len(arity);types=['B','O','K']+['V']*(n-3);out=cj(0)
 for ids in extalloc(arity):
  for perm in it.permutations(range(1,n)):
   order=[0]+list(perm);m=(1,0);P=None
   for i in order:
    r=(-m[0],-m[1]);s=(m[0],m[1]+shifts[types[i]]-len(ids[i]))
    A=Bmat3(r,s,ids[i])if i==0 else Omat3(r,s,ids[i],oj)if i==1 else Kmat3(r,s,ids[i],kj)if i==2 else Vmat3(r,s,ids[i])
    X=bigjmm(A,covJ(*s));P=X if P is None else bigjmm(P,X);m=s
   assert m==(1,0)
   out-=.5*(np.trace(P[:,:12,:12],axis1=1,axis2=2)-np.trace(P[:,12:,12:],axis1=1,axis2=2))
 if n==5:out/=2
 return out
kext=np.array([0.,0.,0.,1.]);gdirs=(2,0);pB=0
def setup3(k,mu):
 global gdirs,pB
 gdirs=(2,mu);pB=0
 for f in [specJ,sp1J,ordsp2J,seagJ,FJ,LJ,DJ,sourceJ,WVJ,covJ,FcJ,rawBJ,forceJ,rawOJ3,rawKJ3,Bmat3,Omat3,Kmat3,Vmat3]:f.cache_clear()
def eval3(k,mu):
 setup3(k,mu);res=np.full((len(variants),3),ZERO,dtype=object)
 for oj,kj,c in terms:
  res+=c*np.array([cyc3(v,oj,kj)for v in variants],dtype=object)
 return res

u=eval3(None,0);print('mu0 nodes',len(nodes),flush=True)
v=eval3(None,1);w=u-II*v;out=[sum(w[:,i])for i in range(3)]
print('nodes/live',[len(nodes)]+[len(reachable(t))for t in out],flush=True)
for n in [2,4,6,8]:
 kk=(np.array(list(it.product(range(n),repeat=4)))+.5)*2*pi/n-pi
 print('N',n,'data',[evdag(t,kk).mean()for t in out],flush=True)
