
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
@lru_cache(None)
def Fvertex(gauges):
 # each entry (p_tuple,mu,color); returns [spin a,b,color]
 moms=np.array([g[0]for g in gauges]).reshape(-1,4);pos,coef=frecord(tuple(g[1]for g in gauges),tuple(g[2]for g in gauges))
 if len(pos)==0:return np.zeros((2,2,3),complex)
 phase=np.exp(1j*np.einsum('nld,ld->n',pos,moms))
 ff=np.einsum('n,nmc->mc',phase,coef)
 return np.einsum('mab,mc->abc',Fspin,ff)
@lru_cache(None)
def Lvertex(gauges,p,sc):
 # returns charge spinor a, F spin b,c, tangent spin i, output adj color
 moms=np.array([g[0]for g in gauges]+[p]);pos,coef=lrecord(tuple(g[1]for g in gauges),tuple(g[2]for g in gauges),sc)
 if len(pos)==0:return np.zeros((2,2,2,4,3),complex)
 phase=np.exp(1j*np.einsum('nld,ld->n',pos,moms));ll=np.einsum('n,nmdr->mdr',phase,coef)
 return np.einsum('mbc,dai,mdr->abcir',Fspin,G[:,:2,:],ll)
@lru_cache(None)
def Dvertex(gauges,p,sc):
 # returns D spin output a,input i and adj output color
 pin=np.array(p);n=len(gauges)
 if n==0:
  out=np.zeros((4,4,3),complex);out[:,:,sc]=D0(pin[None,:])[0];return out
 if n==1:
  k,mu,a=gauges[0];return sp1(pin,np.array(k),mu)[:,:,None]*AD[a,:,sc][None,None,:]
 (k,mu,a),(l,nu,b)=gauges;k=np.array(k);l=np.array(l)
 AB=AD[a]@AD[b];BA=AD[b]@AD[a]
 out=ordsp2(pin,k,l,mu,nu)[:,:,None]*AB[:,sc]+ordsp2(pin,l,k,nu,mu)[:,:,None]*BA[:,sc]
 if mu==nu:out+=spseag(pin,k,l,mu)[:,:,None]*(AB+BA)[:,sc]/2
 return out
@lru_cache(None)
def source(gauges,p,sc):
 # projected physical -eps/5 direct qO minus F00(DX)0; one spin phase -i
 n=len(gauges);ans=np.zeros(4,complex);dr=np.zeros(4,complex);ec=np.zeros(4,complex)
 for mask in range(1,1<<n):
  fs=tuple(gauges[j]for j in range(n)if mask>>j&1);ls=tuple(gauges[j]for j in range(n)if not(mask>>j&1))
  F=Fvertex(fs);L=Lvertex(ls,p,sc);D=Dvertex(ls,p,sc)
  for a,b in it.product(range(2),repeat=2):
   v=up[a,b]/10
   dr+=v*(L[a,0,0]@F[b,0]+L[a,b,0]@F[0,0])
  ec+=D[0]@F[0,0]
 ans=-1j*(dr-ec);ans[:2]=0
 return ans
def test():
 p=(0.,0.,0.,.001);g=((0.,0.,0.,.002),0,2)
 print('tree source diff',source((g,),p,2),'expected O(k p³)')
 for c in range(3):
  for mu in range(4):
   k=np.array([.12,-.2,.3,.4]);v=Lvertex((),momkey(k),c)
   # compare with direct linear clover variation in eq4
   kh=2*np.sin(k/2);cs=np.cos(k/2)
   ex=sum(Fspin[m,0,0]*(-1j*cs[a]*cs[b]*(kh[a]*cs[b]*G[b,1,2]-kh[b]*cs[a]*G[a,1,2]))for m,(a,b) in enumerate(planes))
   assert abs(v[1,0,0,2,c]-ex)<1e-13
 print('linear tangent exact numerical checks pass')

# General momentum quadratic cycle at external spin p=0, external transverse gauge (P e4,mu=0,color=2).
def gidx(m,c):return 3*m+c
def sidx(si,c,u=0):return 12+12*u+3*si+c
def blank():return np.zeros((36,36),complex)
def cov(k):
 k=np.array(k);den=(4*np.sin(k/2)**2).sum();out=blank()
 out[:12,:12]=np.eye(12)/den
 out[12:24,12:24]=np.kron(-np.linalg.inv(D0(k[None,:])[0])@Ci,np.eye(3))
 out[24:,24:]=np.kron(Ci,np.eye(3))
 return out
@lru_cache(None)
def WV(gauges):
 moms=np.array([g[0]for g in gauges]);pos,coef=wrecord(tuple(g[1]for g in gauges),tuple(g[2]for g in gauges))
 if len(pos)==0:return 0j
 return np.exp(1j*np.einsum('nld,ld->n',pos,moms))@coef
def iscolor2(a,b,c,extg):
 if extg:return len({a,b,c})==3 # n=2 source with one ext gauge or V1 mixed? condition c=2 external gauge or spin.
 return a==b
def Bmat(r,s,P,eg,es):
 M=blank();gg=(P,0,2)
 if es:
  for m,n,a,b in it.product(range(4),range(4),range(3),range(3)):
   if eg:
    if a!=b:continue
   else:
    if len({a,b,2})<3:continue
   g=((r,m,a),(s,n,b))+( (gg,) if eg else () )
   M[gidx(m,a),gidx(n,b)]=source(g,(0.,0.,0.,0.),2)[2]
 else:
  for m,a,c in it.product(range(4),range(3),range(3)):
   if eg:
    if len({a,c,2})<3:continue
   elif a!=c:continue
   v=source(((r,m,a),)+((gg,)if eg else()),s,c)
   w=source(((s,m,a),)+((gg,)if eg else()),r,c)
   for si,u in it.product(range(2,4),[0,1]):
    M[gidx(m,a),sidx(si,c,u)]=v[si]
    M[sidx(si,c,u),gidx(m,a)]=w[si]
 return M
def Vmat(r,s,P,eg,es):
 M=blank()
 if eg and not es:
  for mu,nu,a,b in it.product(range(4),range(4),range(3),range(3)):
   if len({a,b,2})<3:continue
   M[gidx(mu,a),gidx(nu,b)]=WV(((r,mu,a),(s,nu,b),(P,0,2)))
  d=C@sp1(np.array(s),np.array(P),0)
  for si,t,a,b in it.product(range(4),range(4),range(3),range(3)):
   M[sidx(si,a),sidx(t,b)]=d[si,t]*AD[2,a,b]
 elif es and not eg:
  for mu,a,c in it.product(range(4),range(3),range(3)):
   if len({a,c,2})<3:continue
   d=C@sp1(np.array(s),np.array(r),mu)
   e=C@sp1(np.array(r),np.array(s),mu)
   for si in range(4):
    M[gidx(mu,a),sidx(si,c)]=d[2,si]*AD[a,2,c]
    M[sidx(si,c),gidx(mu,a)]=e[2,si]*AD[a,2,c]
 elif eg and es:
  gg=(P,0,2)
  for mu,a,c in it.product(range(4),range(3),range(3)):
   d=C@Dvertex(((r,mu,a),gg),s,c)[:,:,2]
   e=C@Dvertex(((s,mu,a),gg),r,c)[:,:,2]
   for si in range(4):
    M[gidx(mu,a),sidx(si,c)]=d[2,si]
    M[sidx(si,c),gidx(mu,a)]=e[2,si]
 else:raise ValueError
 return M
def signmask(order,masks):
 seq=[]
 for i in order:seq.extend(masks[i])
 return (-1)**sum(x>y for j,x in enumerate(seq)for y in seq[j+1:])
def cycle(k,P,vertices):
 n=len(vertices);masks=[[0]+([1]if es else[])if B else ([1]if es else[]) for B,eg,es in vertices]
 m=sum(len(x)%2 for x in masks);sg=(-1)**(m*(m-1)//2);v=0j
 for perm in it.permutations(range(1,n)):
  order=[0]+list(perm);mom=np.array(k);p=None
  for i in order:
   B,eg,es=vertices[i];r=-mom;s=mom+(int(B)-int(eg))*np.array(P)
   M=(Bmat if B else Vmat)(momkey(r),momkey(s),P,eg,es)
   X=M@cov(s);p=X if p is None else p@X
   mom=s
  assert np.max(abs(mom-k))<1e-13
  v+=.5*sg*signmask(order,masks)*(np.trace(p[:12,:12])-np.trace(p[12:,12:]))
 return v
def evaluate(k,P):
 # use relabeled external gauge/fermion. Each topology already divided by internal quadratic cycle symmetry.
 configs=[[(True,True,True)],[(True,False,True),(False,True,False)],[(True,True,False),(False,False,True)],[(True,False,False),(False,True,False),(False,False,True)],[(True,False,False),(False,True,True)]]
 vals=np.array([cycle(k,P,v)for v in configs])
 # external scalar gauge and theta spin, divide raw derivative test -P4²/2 later.
 Fvertex.cache_clear();Lvertex.cache_clear();Dvertex.cache_clear();source.cache_clear();WV.cache_clear()
 return vals
def report(k):
 for eps in [0,.01,.02,.04]:
  P=(0.,0.,0.,eps);v=evaluate(k,P)
  print('k',k,'eps',eps,'pieces',v,'sum',v.sum(),flush=True)

def constward(g,p,sc,nu,eps=1e-5):
 zero=(0.,0.,0.,0.);act=source(g+((zero,nu,2),),p,sc)
 est=np.zeros(4,complex);dq=np.eye(4)[nu]*eps
 for j,(k,mu,c) in enumerate(g):
  for d in range(3):
   w=AD[2,d,c]
   if w==0:continue
   gp=list(g);gm=list(g);gp[j]=(momkey(np.array(k)+dq),mu,d);gm[j]=(momkey(np.array(k)-dq),mu,d)
   est+=-1j*w*(source(tuple(gp),p,sc)-source(tuple(gm),p,sc))/(2*eps)
 for d in range(3):
  w=AD[2,d,sc]
  if w:est+=-1j*w*(source(g,momkey(np.array(p)+dq),d)-source(g,momkey(np.array(p)-dq),d))/(2*eps)
 return act,est
p=(.2,.1,-.3,.5)
for g,sc in [((((.3,-.2,.5,.4),0,0),),1),((((.3,-.2,.5,.4),0,0),((-.1,.4,-.3,.2),2,0)),2),((((.3,-.2,.5,.4),0,0),((-.1,.4,-.3,.2),2,2)),0)]:
 for nu in range(4):
  a,b=constward(g,p,sc,nu);print(len(g),nu,np.linalg.norm(a),np.linalg.norm(b),np.max(abs(a-b)),np.max(abs(a+b)),flush=True)
