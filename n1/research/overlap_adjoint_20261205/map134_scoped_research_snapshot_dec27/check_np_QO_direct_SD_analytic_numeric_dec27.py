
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

# Taylor coefficients in P=epsilon e4 through ordinary order epsilon².
def cj(a):
 a=np.asarray(a,dtype=complex);return np.stack([a,np.zeros_like(a),np.zeros_like(a)])
def jm(a,b):return np.stack([sum(a[i]*b[n-i]for i in range(n+1))for n in range(3)])
def jmm(a,b):return np.stack([sum(a[i]@b[n-i]for i in range(n+1))for n in range(3)])
def ji(a):
 b0=1/a[0];b1=-a[1]*b0*b0;b2=-(a[2]*b0+a[1]*b1)*b0;return np.stack([b0,b1,b2])
def jd(a,b):return jm(a,ji(b))
def jscale(a,b):return np.asarray(a)*b
def jsqrt(a):
 b0=np.sqrt(a[0]);b1=a[1]/(2*b0);b2=(a[2]-b1*b1)/(2*b0);return np.stack([b0,b1,b2])
def jsc(a,b,mu):
 t=a*loopk[mu];q=b*kext[mu];s=np.sin(t);c=np.cos(t)
 return np.array([s,q*c,-q*q*s/2]),np.array([c,-q*s,-q*q*c/2])
def jexpand(a):return a[...,None,None]
def jsm(a,M):return a[:,None,None]*M
@lru_cache(None)
def specJ(a,b):
 ss=np.array([jsc(a,b,mu)[0]for mu in range(4)]).T
 cc=np.array([jsc(a,b,mu)[1]for mu in range(4)]).T
 m=cj(3)-cc.sum(1);snG=np.einsum('na,aij->nij',ss,G)
 V=jsqrt(jm(m,m)+sum(jm(ss[:,i],ss[:,i])for i in range(4)))
 A=jsm(m,I)+1j*snG;H=ch@A;sg=jd(H,V[:,None,None]);P=[(cj(I)-sg)/2,(cj(I)+sg)/2];D=(cj(I)+ch@sg)/2
 return V,P,D,m,snG
def H1J(a,b,c,d,mu):
 ss,co=jsc(a+c/2,b+d/2,mu)
 return ch@(jsm(co,G[mu])-1j*jsm(ss,I))
@lru_cache(None)
def sp1J(a,b,c,d,mu):
 Wo,Po,_,_,_=specJ(a+c,b+d);Wi,Pi,_,_,_=specJ(a,b);V=H1J(a,b,c,d,mu)
 Y=jmm(jmm(Po[0],V),Pi[1])+jmm(jmm(Po[1],V),Pi[0])
 return jd(ch@Y,(Wo+Wi)[:,None,None])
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
 return ch@Y/2
@lru_cache(None)
def seagJ(a,b,c,d,e,f,mu):
 Wo,Po,_,_,_=specJ(a+c+e,b+d+f);Wi,Pi,_,_,_=specJ(a,b)
 ss,co=jsc(a+(c+e)/2,b+(d+f)/2,mu);V=-ch@(jsm(co,I)-1j*jsm(ss,G[mu]))
 Y=jmm(jmm(Po[0],V),Pi[1])+jmm(jmm(Po[1],V),Pi[0])
 return jd(ch@Y,(Wo+Wi)[:,None,None])
def phaseJ(pos,ps):
 if len(pos)==0:return np.empty((3,0),complex)
 a=np.array([x[0]for x in ps]);b=np.array([x[1]for x in ps]);ph=np.exp(1j*np.einsum('nld,l,d->n',pos,a,loopk));d=np.einsum('nld,l,d->n',pos,b,kext)
 return np.stack([ph,1j*d*ph,-.5*d*d*ph])
@lru_cache(None)
def FJ(gauges):
 pos,coef=frecord(tuple(g[2]for g in gauges),tuple(g[3]for g in gauges))
 if len(pos)==0:return cj(np.zeros((2,2,3),complex))
 phase=phaseJ(pos,[g[:2]for g in gauges]);ff=np.einsum('jn,nmc->jmc',phase,coef)
 return np.einsum('mab,jmc->jabc',Fspin,ff)
@lru_cache(None)
def LJ(gauges,p,sc):
 pos,coef=lrecord(tuple(g[2]for g in gauges),tuple(g[3]for g in gauges),sc)
 if len(pos)==0:return cj(np.zeros((2,2,2,4,3),complex))
 phase=phaseJ(pos,[g[:2]for g in gauges]+[p]);ll=np.einsum('jn,nmdr->jmdr',phase,coef)
 return np.einsum('mbc,dai,jmdr->jabcir',Fspin,G[:,:2,:],ll)
@lru_cache(None)
def DJ(gauges,p,sc):
 a,b=p;n=len(gauges)
 if n==0:
  out=np.zeros((3,4,4,3),complex);out[:,:,:,sc]=specJ(a,b)[2];return out
 if n==1:
  c,d,mu,ca=gauges[0];return sp1J(a,b,c,d,mu)[:,:,:,None]*AD[ca,:,sc][None,None,None,:]
 (c,d,mu,ca),(e,f,nu,cb)=gauges;AB=AD[ca]@AD[cb];BA=AD[cb]@AD[ca]
 out=ordsp2J(a,b,c,d,e,f,mu,nu)[:,:,:,None]*AB[:,sc]+ordsp2J(a,b,e,f,c,d,nu,mu)[:,:,:,None]*BA[:,sc]
 if mu==nu:out+=seagJ(a,b,c,d,e,f,mu)[:,:,:,None]*(AB+BA)[:,sc]/2
 return out
@lru_cache(None)
def sourceJ(gauges,p,sc):
 n=len(gauges);dr=cj(np.zeros(4));ec=cj(np.zeros(4))
 for mask in range(1,1<<n):
  fs=tuple(gauges[j]for j in range(n)if mask>>j&1);ls=tuple(gauges[j]for j in range(n)if not(mask>>j&1))
  F=FJ(fs);L=LJ(ls,p,sc);D=DJ(ls,p,sc)
  for a,b in it.product(range(2),repeat=2):
   v=up[a,b]/10;dr+=v*(jmm(L[:,a,0,0],F[:,b,0,:,None]).squeeze(-1)+jmm(L[:,a,b,0],F[:,0,0,:,None]).squeeze(-1))
  ec+=jmm(D[:,0],F[:,0,0,:,None]).squeeze(-1)
 ans=-1j*(dr-ec);ans[:,:2]=0
 return ans
@lru_cache(None)
def WVJ(gauges):
 pos,coef=wrecord(tuple(g[2]for g in gauges),tuple(g[3]for g in gauges))
 if len(pos)==0:return cj(0)
 return phaseJ(pos,[g[:2]for g in gauges])@coef
def gidx(m,c):return 3*m+c
def sidx(si,c,u=0):return 12+12*u+3*si+c
def blank():return np.zeros((3,36,36),complex)
@lru_cache(None)
def covJ(a,b):
 den=4*sum(jm(jsc(a/2,b/2,mu)[0],jsc(a/2,b/2,mu)[0])for mu in range(4));M=blank()
 M[:,:12,:12]=ji(den)[:,None,None]*np.eye(12)
 W,P,D,m,snG=specJ(a,b);R0=cj(I)-1j*jd(snG,(W+m)[:,None,None]);S=-R0@Ci
 for j in range(3):M[j,12:24,12:24]=np.kron(S[j],np.eye(3))
 M[0,24:,24:]=np.kron(Ci,np.eye(3));return M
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
  d=C@sp1J(*s,0,1,gext)
  for si,t,a,b in it.product(range(4),range(4),range(3),range(3)):
   M[:,sidx(si,a),sidx(t,b)]=d[:,si,t]*AD[2,a,b]
 elif es and not eg:
  for mu,a,c in it.product(range(4),range(3),range(3)):
   if len({a,c,2})<3:continue
   d=C@sp1J(*s,*r,mu);e=C@sp1J(*r,*s,mu)
   for si in range(4):
    M[:,gidx(mu,a),sidx(si,c)]=d[:,2,si]*AD[a,2,c]
    M[:,sidx(si,c),gidx(mu,a)]=e[:,2,si]*AD[a,2,c]
 elif eg and es:
  gg=(0,1,gext,2)
  for mu,a,c in it.product(range(4),range(3),range(3)):
   d=C@DJ((r+(mu,a),gg),s,c)[:,:,:,2]
   e=C@DJ((s+(mu,a),gg),r,c)[:,:,:,2]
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
  v+=.5*sg*signmask(order,masks)*(np.trace(p[:,:12,:12],axis1=1,axis2=2)-np.trace(p[:,12:,12:],axis1=1,axis2=2))
 return v
configs=[[(True,True,True)],[(True,False,True),(False,True,False)],[(True,True,False),(False,False,True)],[(True,False,False),(False,True,False),(False,False,True)],[(True,False,False),(False,True,True)]]
kext=np.array([0,0,1j,1]);gext=0
def evaluateJ(k,mu):
 global loopk,gext
 loopk=np.array(k);gext=mu
 for f in [specJ,sp1J,ordsp2J,seagJ,FJ,LJ,DJ,sourceJ,WVJ,covJ,BmatJ,VmatJ]:f.cache_clear()
 return np.array([cycleJ(v)for v in configs])

def selfdual(k):return evaluateJ(k,0)+1j*evaluateJ(k,1)
for n in [2,4]:
 acc=np.zeros((5,3),complex)
 for j,k in enumerate((np.array(list(it.product(range(n),repeat=4)))+.5)*2*pi/n-pi):
  acc+=selfdual(k)
  if j%64==0:print('at',n,j,flush=True)
 acc/=n**4;print('SD N',n,'coeffs',acc,'sum',acc.sum(0),'relative -1/4',-acc.sum(0)[2]/4,flush=True)
