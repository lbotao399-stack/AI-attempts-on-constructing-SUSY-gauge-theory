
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
def BmatJ(r,s,eg,es):
 M=blank();gg=(0,1,gext,2)
 if es:
  for mu,nu,a,b in it.product(range(4),range(4),range(3),range(3)):
   if eg:
    if a!=b:continue
   else:
    if len({a,b,2})<3:continue
   gs=(r+(mu,a),s+(nu,b))+((gg,)if eg else())
   M[:,gidx(mu,a),gidx(nu,b)]=sourceJ(gs,(0,0),2)[:,2]
 else:
  for mu,a,c in it.product(range(4),range(3),range(3)):
   if eg:
    if len({a,c,2})<3:continue
   elif a!=c:continue
   v=sourceJ((r+(mu,a),)+((gg,)if eg else()),s,c)
   w=sourceJ((s+(mu,a),)+((gg,)if eg else()),r,c)
   for si,u in it.product(range(2,4),[0,1]):
    M[:,gidx(mu,a),sidx(si,c,u)]=v[:,si];M[:,sidx(si,c,u),gidx(mu,a)]=w[:,si]
 return M
@lru_cache(None)
def VmatJ(r,s,eg,es):
 M=blank()
 if eg and not es:
  for mu,nu,a,b in it.product(range(4),range(4),range(3),range(3)):
   if len({a,b,2})<3:continue
   M[:,gidx(mu,a),gidx(nu,b)]=WVJ((r+(mu,a),s+(nu,b),(0,1,gext,2)))
  d=CN@sp1J(*s,0,1,gext)
  for si,t,a,b in it.product(range(4),range(4),range(3),range(3)):
   M[:,sidx(si,a),sidx(t,b)]=d[:,si,t]*AD[2,a,b]
 elif es and not eg:
  for mu,a,c in it.product(range(4),range(3),range(3)):
   if len({a,c,2})<3:continue
   d=CN@sp1J(*s,*r,mu);e=CN@sp1J(*r,*s,mu)
   for si in range(4):
    M[:,gidx(mu,a),sidx(si,c)]=d[:,2,si]*AD[a,2,c]
    M[:,sidx(si,c),gidx(mu,a)]=e[:,2,si]*AD[a,2,c]
 elif eg and es:
  gg=(0,1,gext,2)
  for mu,a,c in it.product(range(4),range(3),range(3)):
   d=CN@DJ((r+(mu,a),gg),s,c)[:,:,:,2]
   e=CN@DJ((s+(mu,a),gg),r,c)[:,:,:,2]
   for si in range(4):
    M[:,gidx(mu,a),sidx(si,c)]=d[:,2,si];M[:,sidx(si,c),gidx(mu,a)]=e[:,2,si]
 else:raise ValueError
 return M
def signmask(order,masks):
 seq=[]
 for i in order:seq.extend(masks[i])
 return (-1)**sum(x>y for j,x in enumerate(seq)for y in seq[j+1:])
def cycleJ(vertices):
 n=len(vertices);masks=[[0]+([1]if es else[])if B else ([1]if es else[])for B,eg,es in vertices]
 m=sum(len(x)%2 for x in masks);sg=(-1)**(m*(m-1)//2);v=cj(0)
 for perm in it.permutations(range(1,n)):
  order=[0]+list(perm);mom=(1,0);p=None
  for i in order:
   B,eg,es=vertices[i];r=(-mom[0],-mom[1]);s=(mom[0],mom[1]+int(B)-int(eg))
   M=(BmatJ if B else VmatJ)(r,s,eg,es);X=jmm(M,covJ(*s));p=X if p is None else jmm(p,X);mom=s
  assert mom==(1,0)
  v+=nt(.5*sg)*signmask(order,masks)*(np.trace(p[:,:12,:12],axis1=1,axis2=2)-np.trace(p[:,12:,12:],axis1=1,axis2=2))
 return v
configs=[[(True,True,True)],[(True,False,True),(False,True,False)],[(True,True,False),(False,False,True)],[(True,False,False),(False,True,False),(False,False,True)],[(True,False,False),(False,True,True)]]
kext=np.array([0,0,1j,1]);gext=0
def evaluateJ(k,mu):
 global loopk,gext
 loopk=np.array(k);gext=mu
 for f in [specJ,sp1J,ordsp2J,seagJ,FJ,LJ,DJ,sourceJ,WVJ,covJ,BmatJ,VmatJ]:f.cache_clear()
 return np.array([cycleJ(v)for v in configs],dtype=object)
# Exact reduced half-angle algebra over x_i, with sh/ch parity masks.
from sympy.polys.rings import ring
RP,x0,x1,x2,x3,W,T,B,A=ring('x0,x1,x2,x3,W,T,B,A',QQ_I);xs=[x0,x1,x2,x3]
def mono(e):return RP.from_dict({tuple(e):QQ_I.one})
invvars=[mono([-1 if j==i else 0 for j in range(8)])for i in range(8)]
ap=sum(xs);bp=W-1+ap/2;den_lookup={}
for powers in it.product(range(4),repeat=4):
 if sum(powers)>3:continue
 pol=math.prod(x**n for x,n in zip([W,1+W,bp,ap],powers));iv=math.prod(x**n for x,n in zip(invvars[4:],powers))
 coef=pol[max(pol)];den_lookup[tuple(sorted((pol/coef).items()))]=iv*coef
fac=[x/4 for x in xs]+[1-x/4 for x in xs]
mp=[math.prod(fac[i]for i in range(8)if mask&(1<<i))for mask in range(256)]
def padd(a,b):
 out=a.copy()
 for m,p in b.items():
  q=out.get(m,RP.zero)+p
  if q:out[m]=q
  else:out.pop(m,None)
 return out
def pmul(a,b):
 out={}
 for m,p in a.items():
  for n,q in b.items():
   j=m^n;z=p*q*mp[m&n];v=out.get(j,RP.zero)+z
   if v:out[j]=v
   else:out.pop(j,None)
 return out
inp={'w':{0:W}}
for i in range(4):
 inp['s'+str(i)]={(1<<i)|(1<<(i+4)):RP(2)}
 inp['c'+str(i)]={0:1-xs[i]/2}
 inp['sh'+str(i)]={1<<i:RP.one}
 inp['ch'+str(i)]={1<<(i+4):RP.one}

def invmap(out):
 invs=[i for i in reachable(out)if nodes[i][0]=='v'];live=set()
 for i in invs:live.update(reachable(N(i)))
 live=sorted(live);val={};imap={}
 for i in live:
  n=nodes[i];op=n[0]
  if op=='c':v={0:RP(n[1])} if n[1] else {}
  elif op=='i':v=inp[n[1]]
  elif op=='a':v=padd(val[n[1]],val[n[2]])
  elif op=='m':v=pmul(val[n[1]],val[n[2]])
  else:
   a=val[n[1]];assert list(a)==[0];q=a[0];co=q[max(q)]
   if len(q)==1 and next(iter(q))==(0,)*8:z=RP(1/co)
   else:
    z=den_lookup.get(tuple(sorted((q/co).items())));assert z is not None,q
    z=z/co
   assert len(z)==1
   ex,c=next(iter(z.items()));assert all(e==0 for e in ex[:4]);imap[i]=(ex[4:],c)
   v={0:z}
  val[i]=v
 print('INVERSE_MAP',len(invs),len(live),[(i,ex,str(c.x),str(c.y))for i,(ex,c) in imap.items()],flush=True)
 return imap
v0=evaluateJ(np.zeros(4),0);v1=evaluateJ(np.zeros(4),1);vals=v0+II*v1;out=-sum(vals[:,2])/4;print('nodes/live',len(nodes),len(reachable(out)),flush=True)

imap=invmap(out)

# Fully parity-pruned, real numerator straight-line circuit in x_i and W parity.
xx=[make(('i','X%d'%i))for i in range(4)];AA=sum(xx,ZERO);UU=ONE+sum((xx[i]*xx[j]for i in range(4)for j in range(i+1,4)),ZERO)/2
PZERO=(ZERO,ZERO);PONE=(ONE,ZERO);PW=(ZERO,ONE)
def pa(a,b):return a[0]+b[0],a[1]+b[1]
def pn(a):return -a[0],-a[1]
def pscale(a,c):return a[0]*c,a[1]*c
def pnonzero(a):return a[0].i!=ZERO.i or a[1].i!=ZERO.i
@lru_cache(None)
def pcmul(a0,a1,b0,b1):
 a=(N(a0),N(a1));b=(N(b0),N(b1))
 return a[0]*b[0]+UU*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def pm(a,b):
 if not pnonzero(a)or not pnonzero(b):return PZERO
 aa=(a[0].i,a[1].i);bb=(b[0].i,b[1].i)
 if aa>bb:aa,bb=bb,aa
 return pcmul(*aa,*bb)
PF=[PW,pa(PONE,PW),pa((AA/2-1,ZERO),PW),(AA,ZERO)]
@lru_cache(None)
def pfactor(d):
 r=PONE
 for i,n in enumerate(d):
  for j in range(n):r=pm(r,PF[i])
 return r
MP=[ONE]
for m in range(1,256):
 i=(m&-m).bit_length()-1;MP.append(MP[m^(1<<i)]*(xx[i]/4 if i<4 else ONE-xx[i-4]/4))
zden=(0,0,0,0);zv=(zden,{})
ip={'w':{0:PW}}
for i in range(4):
 ip['s'+str(i)]={(1<<i)|(1<<(i+4)):(nt(2),ZERO)}
 ip['c'+str(i)]={0:(ONE-xx[i]/2,ZERO)}
 ip['sh'+str(i)]={1<<i:PONE}
 ip['ch'+str(i)]={1<<(i+4):PONE}
def buildnum(out):
 live=reachable(out);poss={};need={i:set()for i in live}
 for i in live:
  n=nodes[i];op=n[0]
  if op=='c':p=({0}if n[1].x else set())|({256}if n[1].y else set())
  elif op=='i':p=set(ip[n[1]])
  elif op=='a':p=poss[n[1]]|poss[n[2]]
  elif op=='m':p={a^b for a in poss[n[1]]for b in poss[n[2]]}
  else:p={0}
  poss[i]=p
 need[out.i]={m for m in poss[out.i]if not(m&15)and not(m&256)}
 for i in reversed(live):
  n=nodes[i];op=n[0];p=need[i]
  if op=='a':
   for j in n[1:]:need[j]|=p&poss[j]
  elif op=='m':
   for a in poss[n[1]]:
    bs={b for b in poss[n[2]]if a^b in p}
    if bs:need[n[1]].add(a);need[n[2]]|=bs
 # inverse already known, don't propagate its denominator.
 ref={i:0 for i in live}
 for i in live:
  n=nodes[i]
  if n[0] in ['a','m']and need[i]:
   for j in n[1:]:ref[j]+=1
 val={}
 def addv(a,b,needed):
  da,va=a;db,vb=b
  if not va:return db,{m:p for m,p in vb.items()if m in needed}
  if not vb:return da,{m:p for m,p in va.items()if m in needed}
  d=tuple(max(x,y)for x,y in zip(da,db));r=pfactor(tuple(x-y for x,y in zip(d,da)));s=pfactor(tuple(x-y for x,y in zip(d,db)))
  vv={}
  for m in needed:
   p=pa(pm(va.get(m,PZERO),r),pm(vb.get(m,PZERO),s))
   if pnonzero(p):vv[m]=p
  return d,vv
 def mulv(a,b,needed):
  da,va=a;db,vb=b;d=tuple(x+y for x,y in zip(da,db));vv={}
  for m,p in va.items():
   for n,q in vb.items():
    k=m^n
    if k not in needed:continue
    c=MP[(m&n)&255]
    if (m&n)&256:c=-c
    z=pa(vv.get(k,PZERO),pscale(pm(p,q),c))
    if pnonzero(z):vv[k]=z
    else:vv.pop(k,None)
  return d,vv
 for ind,i in enumerate(live):
  n=nodes[i];op=n[0];p=need[i]
  if not p:v=zv
  elif op=='c':
   vv={}
   if 0 in p and n[1].x:vv[0]=(nt(QQ_I(n[1].x,0)),ZERO)
   if 256 in p and n[1].y:vv[256]=(nt(QQ_I(n[1].y,0)),ZERO)
   v=zden,vv
  elif op=='i':v=zden,{m:a for m,a in ip[n[1]].items()if m in p}
  elif op=='a':v=addv(val[n[1]],val[n[2]],p)
  elif op=='m':v=mulv(val[n[1]],val[n[2]],p)
  else:
   ex,c=imap[i];assert c.y==0
   v=tuple(-n for n in ex),{0:(nt(c),ZERO)}
  val[i]=v
  if op in ['a','m'] and p:
   for j in n[1:]:
    ref[j]-=1
    if ref[j]==0:del val[j]
  if ind%4000==0:print('NUMCIRCUIT',ind,len(nodes),'live',len(val),flush=True)
 d,v=val[out.i];print('NUMCIRCUIT_OUTPUT',d,[(m,p[0].i,p[1].i)for m,p in v.items()],flush=True)
 return d,v
den,roots=buildnum(out)
# metadata exact structural integer denominator, coefficient L1 and coordinate degree.
def metadata(roots):
 live=sorted(set().union(*(set(reachable(p))for p in roots)));meta={}
 for i in live:
  n=nodes[i];op=n[0]
  if op=='c':
   assert n[1].y==0
   z=n[1].x;v=(int(z.denominator),abs(int(z.numerator)),(0,0,0,0))
  elif op=='i':
   assert n[1].startswith('X');a=int(n[1][1:]);v=(1,1,tuple(int(j==a)for j in range(4)))
  else:
   assert op in ['a','m'];Da,La,ga=meta[n[1]];Db,Lb,gb=meta[n[2]]
   if op=='a':
    D=math.lcm(Da,Db);v=(D,La*(D//Da)+Lb*(D//Db),tuple(max(x,y)for x,y in zip(ga,gb)))
   else:v=(Da*Db,La*Lb,tuple(x+y for x,y in zip(ga,gb)))
  meta[i]=v
 for p in roots:
  D,L,g=meta[p.i];print('NUM_META',p.i,'den_bits',D.bit_length(),'L_bits',L.bit_length(),'degrees',g,'digits',math.prod(x+1 for x in g),flush=True)
 print('NUM_LIVE',len(live),flush=True)
 return live,meta
rr=[p for v in roots.values()for p in v];live,meta=metadata(rr)

import ctypes as CT,ctypes.util
_gmp=CT.CDLL(ctypes.util.find_library('gmp'))
class _MPZ(CT.Structure):
 _fields_=[('alloc',CT.c_int),('size',CT.c_int),('limbs',CT.c_void_p)]
_PZ=CT.POINTER(_MPZ);_SZ=CT.c_size_t
for f in ['init','clear']:
 getattr(_gmp,'__gmpz_'+f).argtypes=[_PZ]
for f in ['add','mul','divexact']:
 getattr(_gmp,'__gmpz_'+f).argtypes=[_PZ,_PZ,_PZ]
getattr(_gmp,'__gmpz_set_si').argtypes=[_PZ,CT.c_long]
getattr(_gmp,'__gmpz_mul_2exp').argtypes=[_PZ,_PZ,CT.c_ulong]
getattr(_gmp,'__gmpz_neg').argtypes=[_PZ,_PZ]
getattr(_gmp,'__gmpz_import').argtypes=[_PZ,_SZ,CT.c_int,_SZ,CT.c_int,_SZ,CT.c_void_p]
getattr(_gmp,'__gmpz_export').argtypes=[CT.c_void_p,CT.POINTER(_SZ),CT.c_int,_SZ,CT.c_int,_SZ,_PZ]
getattr(_gmp,'__gmpz_export').restype=CT.c_void_p
getattr(_gmp,'__gmpz_sizeinbase').argtypes=[_PZ,CT.c_int];getattr(_gmp,'__gmpz_sizeinbase').restype=_SZ
class Z:
 __slots__=('v',)
 def __init__(self,a=None,shift=None):
  self.v=_MPZ();getattr(_gmp,'__gmpz_init')(CT.byref(self.v))
  if shift is not None:
   getattr(_gmp,'__gmpz_set_si')(CT.byref(self.v),1);getattr(_gmp,'__gmpz_mul_2exp')(CT.byref(self.v),CT.byref(self.v),shift)
  elif a is not None:
   if -(1<<62)<=a<(1<<62):getattr(_gmp,'__gmpz_set_si')(CT.byref(self.v),a)
   else:
    x=abs(a).to_bytes((abs(a).bit_length()+7)//8,'little')
    getattr(_gmp,'__gmpz_import')(CT.byref(self.v),len(x),-1,1,0,0,CT.c_char_p(x))
    if a<0:getattr(_gmp,'__gmpz_neg')(CT.byref(self.v),CT.byref(self.v))
 def __del__(self):
  getattr(_gmp,'__gmpz_clear')(CT.byref(self.v))
 def __add__(self,b):
  c=Z();getattr(_gmp,'__gmpz_add')(CT.byref(c.v),CT.byref(self.v),CT.byref(b.v));return c
 def __mul__(self,b):
  c=Z();getattr(_gmp,'__gmpz_mul')(CT.byref(c.v),CT.byref(self.v),CT.byref(b.v));return c
 def de(self,b):
  c=Z();getattr(_gmp,'__gmpz_divexact')(CT.byref(c.v),CT.byref(self.v),CT.byref(b.v));return c
 def bytes(self):
  n=_SZ();sz=(getattr(_gmp,'__gmpz_sizeinbase')(CT.byref(self.v),2)+7)//8;buf=CT.create_string_buffer(sz)
  getattr(_gmp,'__gmpz_export')(buf,CT.byref(n),-1,1,0,0,CT.byref(self.v));return (-1 if self.v.size<0 else 1),buf.raw[:n.value]
@lru_cache(None)
def zsmall(n):return Z(n)
def metalive(roots):
 live=sorted(set().union(*(set(reachable(p))for p in roots)));M={};ops={}
 for i in live:
  n=nodes[i];op=n[0]
  if op=='c':
   assert n[1].y==0;z=n[1].x;D=int(z.denominator);L=abs(int(z.numerator));g=(0,0,0,0);C=L;ops[i]=int(z.numerator)
  elif op=='i':
   assert n[1].startswith('X');a=int(n[1][1:]);D=L=C=1;g=tuple(int(j==a)for j in range(4));ops[i]=a
  else:
   assert op in ['a','m'];Da,La,ga,Ca=M[n[1]];Db,Lb,gb,Cb=M[n[2]]
   if op=='a':
    D=math.lcm(Da,Db);sa=D//Da;sb=D//Db;L=La*sa+Lb*sb;C=math.gcd(Ca*sa,Cb*sb);g=tuple(max(x,y)for x,y in zip(ga,gb))
   else:D=Da*Db;L=La*Lb;C=Ca*Cb;g=tuple(x+y for x,y in zip(ga,gb));sa=sb=1
   div=math.gcd(D,C);D//=div;L//=div;C//=div
   ops[i]=(sa,sb,div)
  M[i]=(D,L,g,C)
 for p in roots:
  D,L,g,C=M[p.i];print('CONTENT_META',p.i,D.bit_length(),L.bit_length(),g,C.bit_length(),flush=True)
 return live,M,ops
def eval_integer(roots,live,M,ops,xs):
 ref={i:0 for i in live}
 for i in live:
  n=nodes[i]
  if n[0] in ['a','m']:
   for j in n[1:]:ref[j]+=1
 val={}
 rootset={p.i for p in roots}
 for i in live:
  n=nodes[i];op=n[0]
  if op=='c':v=zsmall(ops[i])
  elif op=='i':v=xs[ops[i]]
  else:
   a,b=val[n[1]],val[n[2]];sa,sb,div=ops[i]
   if op=='a':
    if sa!=1:a=a*zsmall(sa)
    if sb!=1:b=b*zsmall(sb)
    v=a+b
   else:v=a*b
   if div!=1:v=v.de(zsmall(div))
   for j in n[1:]:
    ref[j]-=1
    if ref[j]==0 and j not in rootset:del val[j]
  val[i]=v
 return [val[p.i]for p in roots]
def decode(z,nb,dims):
 sign,buf=z.bytes();base=1<<(8*nb);half=base//2;carry=0;out={};stride=[math.prod(dims[j+1:])for j in range(len(dims))];N=math.prod(dims)
 for i in range(0,len(buf),nb):
  a=int.from_bytes(buf[i:i+nb],'little')+carry;carry=int(a>=half)
  if carry:a-=base
  if a:
   j=i//nb;assert j<N
   out[tuple((j//s)%d for s,d in zip(stride,dims))]=sign*a
 if carry:
  j=(len(buf)+nb-1)//nb;assert j<N
  out[tuple((j//s)%d for s,d in zip(stride,dims))]=sign*carry
 return out

live,M,ops=metalive(rr)

def evalcircuit(k):
 live=sorted(set().union(*(set(reachable(p))for p in rr)));ref={i:0 for i in live}
 for i in live:
  n=nodes[i]
  if n[0] in ['a','m']:
   for j in n[1:]:ref[j]+=1
 X=2*(1-np.cos(k));W=np.sqrt(1+sum(X[:,i]*X[:,j]for i,j in it.combinations(range(4),2))/2);A=X.sum(1);T=W+1;B=W-1+A/2;val={};keep={p.i for p in rr}
 for i in live:
  n=nodes[i];op=n[0]
  if op=='c':v=float(n[1].x)
  elif op=='i':v=X[:,int(n[1][1:])]
  elif op=='a':v=val[n[1]]+val[n[2]]
  elif op=='m':v=val[n[1]]*val[n[2]]
  else:raise ValueError
  if op in ['a','m']:
   for j in n[1:]:
    ref[j]-=1
    if ref[j]==0 and j not in keep:del val[j]
  val[i]=v
 s=0
 for m,p in roots.items():
  assert not(m&15) and not(m&256)
  z=val[p[0].i]+W*val[p[1].i]
  for i in range(4):
   if m&(1<<(i+4)):z=z*np.cos(k[:,i]/2)
  s=s+z
 return s/np.prod(np.array([W**den[0],T**den[1],B**den[2],A**den[3]]),axis=0)
k=np.array([[.7,1.2,1.9,2.7],[1.2,1.4,.9,.6],[2.,2.1,2.2,2.3]])
org=sum(evdag(out,k*np.array(sign))for sign in it.product([-1,1],repeat=4))/16
val=evalcircuit(k);print('CIRCUIT_REPLAY',val,org,'error',np.max(abs(val-org)),flush=True)

# exact packed numerator polynomial, using full integer evaluation if bounded peak.
def peakbytes(live,M,rr,axes,dims,nb):
 stride=[math.prod(dims[j+1:])for j in range(len(dims))];ref={i:0 for i in live};keep={p.i for p in rr}
 for i in live:
  n=nodes[i]
  if n[0] in ['a','m']:
   for j in n[1:]:ref[j]+=1
 size={};total=peak=0
 for i in live:
  D,L,g,C=M[i];v=(sum(g[a]*s for a,s in zip(axes,stride))*8*nb+L.bit_length()+128)//8;size[i]=v;total+=v;peak=max(peak,total)
  n=nodes[i]
  if n[0] in ['a','m']:
   for j in n[1:]:
    ref[j]-=1
    if ref[j]==0 and j not in keep:total-=size[j]
 return peak
def fullpack(rr,live,M,ops):
 dims=[1+max(M[p.i][2][a]for p in rr)for a in range(4)]
 nb=(max(M[p.i][1].bit_length()for p in rr)+9)//8
 stride=[math.prod(dims[j+1:])for j in range(4)];peak=peakbytes(live,M,rr,[0,1,2,3],dims,nb)
 print('PACK_FULL_PLAN',dims,nb,'peak bytes',peak,flush=True)
 if peak>300000000:return None
 xs=[Z(shift=8*nb*s)for s in stride]
 print('PACK_FULL_START',flush=True)
 vals=eval_integer(rr,live,M,ops,xs)
 out=[decode(z,nb,dims)for z in vals]
 print('PACK_FULL_DONE',[len(v)for v in out],flush=True);return out
def interp_pack(rr,live,M,ops):
 deg=[max(M[p.i][2][a]for p in rr)for a in range(4)];ax=max(range(4),key=lambda i:(deg[i],-i));axes=[i for i in range(4)if i!=ax];dims=[deg[i]+1 for i in axes];d=deg[ax]
 nb=(max(M[p.i][1].bit_length()+d*max(1,d).bit_length()for p in rr)+9)//8
 stride=[math.prod(dims[j+1:])for j in range(len(dims))]
 peak=peakbytes(live,M,rr,axes,dims,nb);print('PACK_INTERP_PLAN',ax,dims,nb,d,'peak bytes',peak,flush=True)
 assert peak<800000000
 XX=[None]*4
 for i,s in zip(axes,stride):XX[i]=Z(shift=8*nb*s)
 samples=[{}for p in rr]
 for t in range(d+1):
  XX[ax]=zsmall(t);vals=eval_integer(rr,live,M,ops,XX)
  for j,z in enumerate(vals):
   pp=decode(z,nb,dims)
   for e,c in pp.items():samples[j].setdefault(e,[0]*(d+1))[t]=c
  print('PACK_SAMPLE',t,[len(v)for v in samples],flush=True)
 # Exact Newton coefficients using finite differences and falling factorials.
 basis=[[Fraction(1)]]
 for j in range(1,d+1):
  a=basis[-1];q=[Fraction(0)]*(j+1)
  for k,c in enumerate(a):
   q[k]-=Fraction(j-1,j)*c;q[k+1]+=c/j
  basis.append(q)
 out=[]
 for sample in samples:
  poly={}
  for e,seq0 in sample.items():
   seq=seq0.copy();c=[Fraction(0)]*(d+1)
   for j in range(d+1):
    if seq[0]:
     for k,v in enumerate(basis[j]):c[k]+=seq[0]*v
    seq=[seq[k+1]-seq[k]for k in range(len(seq)-1)]
   for j,v in enumerate(c):
    assert v.denominator==1
    if v:
     z=[0]*4;z[ax]=j
     for i,w in zip(axes,e):z[i]=w
     poly[tuple(z)]=v.numerator
  out.append(poly)
 print('PACK_INTERP_DONE',[len(v)for v in out],flush=True)
 return out
packed=fullpack(rr,live,M,ops)
if packed is None:packed=interp_pack(rr,live,M,ops)
# output exact W parity numerator table and normalize by elementary invariants.
assert list(roots)==[0]
P=RP.zero
for w,p,tab in zip([0,1],rr,packed):
 D=M[p.i][0]
 P+=RP.from_dict({e+(w-den[0],-den[1],-den[2],-den[3]):QQ_I(Fraction(c,D),0)for e,c in tab.items()})
print('PACK_NUMERATOR_TERMS',len(P),flush=True)
def sym_x(v):
 from collections import defaultdict
 o=defaultdict(lambda:QQ_I.zero)
 for e,c in v.items():o[tuple(sorted(e[:4]))+e[4:]]+=QQ_I(c.x,0)
 vv=RP.zero
 for e,c in o.items():
  if not c:continue
  ps=set(it.permutations(e[:4]))
  for p in ps:vv+=RP.from_dict({p+e[4:]:c/len(ps)})
 return vv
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
 Es=[A,e2,e3,e4]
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



num,dn=normalize(elementary_reduce(sym_x(P)))
