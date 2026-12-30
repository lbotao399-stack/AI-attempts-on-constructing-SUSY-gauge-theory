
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

# Quadratic cycle conventional bare B0 K0 R action entries only, no bridge terms.
# 12 gauge, 12 lambda, 12 chi, momentum k/-k. color basis ad(T_a).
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
def flinear(k):
 kh=2*np.sin(k/2);cs=np.cos(k/2)
 return np.array([[1j*cs[a]*cs[b]*(kh[a]*(d==b)-kh[b]*(d==a))for d in range(4)]for a,b in planes])
# matrix index ordering gauge dir*3+color; lambda 12+spin*3+color, chi 24+...
def gidx(mu,a):return 3*mu+a
def sidx(si,a,chi0=0):return 12+12*chi0+3*si+a
def blank():return np.zeros((36,36),complex)
def cov(k):
 den=(4*np.sin(k/2)**2).sum()
 C0=blank();C0[:12,:12]=np.eye(12)/den
 C0[12:24,12:24]=np.kron(-np.linalg.inv(D0(k[None,:])[0])@Ci,np.eye(3))
 C0[24:,24:]=np.kron(Ci,np.eye(3))
 return C0
def B0_half(k,a):
 fl=flinear(k);D=D0((-k)[None,:])[0]
 kh=2*np.sin(k/2);cs=np.cos(k/2)
 force=-cs[:,None]*(np.dot(kh,kh)*np.eye(4)-np.outer(kh,kh))
 mat=np.zeros((4,4),complex) # gauge dir, spin
 for mu in range(4):
  gf=sum((G[r]@G[t])*fl[i,mu]for i,(r,t)in enumerate(planes))
  mat[mu]= (2*gf@D)[a]-sum(G[nu,a]*force[nu,mu]for nu in range(4))
 mat[:,:2]=0 # output plus, charge -1 at grade0
 return -1j*mat # X -> -i psi
def B0(k,a):
 M=blank()
 for eta,kk in [(-1,-k),(1,k)]:
  ma=B0_half(kk,a)
  for mu,si,c in it.product(range(4),range(2,4),range(3)):
   for chi0 in [0,1]:
    g=gidx(mu,c);s=sidx(si,c,chi0)
    if eta==1:M[s,g]+=ma[mu,si] # internal psi -k, gauge k
    else:M[g,s]+=ma[mu,si]
 return M
 
def K0_half(k,b):
 f=(Fspin.T@flinear(k)).transpose(2,1,0) if False else np.einsum('mab,md->dab',Fspin,flinear(k))
 v=np.zeros((4,4),complex)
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
def R0():
 M=blank()
 for c,t,u in it.product(range(3),[0,1],[0,1]):
  a=sidx(1,c,t);b=sidx(dotv,c,u)
  M[a,b]+=.5;M[b,a]-=.5 # Tr X1 Xdotv -> +.5 psi1 psidotv, source η_R even
 return M
EXT=[(0,2),(dotv,2)] # color3 fixed
def V1(k,e):
 M=blank();si,c=EXT[e];p=np.zeros(4)
 for mu in range(4):
  for sign in [-1,1]:
   kg=sign*k;d=C@sp1(-kg,kg,mu)
   for a,t,r in it.product(range(3),range(4),range(3)):
    v=d[si,t]*AD[a,c,r]
    if sign==1:M[sidx(t,r),gidx(mu,a)]+=v
    else:M[gidx(mu,a),sidx(t,r)]+=v
 return M
def V2(k):
 M=blank();p=np.zeros(4);s1,c1=EXT[0];s2,c2=EXT[1]
 for mu,nu in it.product(range(4),repeat=2):
  d1=C@ordsp2(p,-k,k,mu,nu);d2=C@ordsp2(p,k,-k,nu,mu)
  ds=C@spseag(p,-k,k,mu) if mu==nu else None
  for a,b in it.product(range(3),repeat=2):
   AB=AD[a]@AD[b];BA=AD[b]@AD[a]
   M[gidx(mu,a),gidx(nu,b)]=.5*((d1[s1,s2]*AB[c1,c2]+d2[s1,s2]*BA[c1,c2] + (ds[s1,s2]*(AB+BA)[c1,c2]/2 if ds is not None else 0))-(d1[s2,s1]*AB[c2,c1]+d2[s2,s1]*BA[c2,c1]+(ds[s2,s1]*(AB+BA)[c2,c1]/2 if ds is not None else 0)))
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

# exact direct nonlinear clover and Wilson cubic variants of B1/K1
unit=np.eye(4)
def path(mu,nu,sg=1):
 ds=[(mu,1),(nu,1),(mu,-1),(nu,-1)]
 return ds
def edges(ds):
 x=np.zeros(4); out=[]
 for d,sg in ds:
  mid=x+.5*sg*unit[d];out.append((d,sg,mid.copy()));x+=sg*unit[d]
 return out
clpaths=[[edges(ds)for ds in [
 [(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],
 [(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]]for a,b in planes]
wpaths=[edges(path(a,b))for a,b in planes]
def F2_geom(k):
 out=np.zeros((6,4,4),complex)
 for pl,paths in enumerate(clpaths):
  for ed in paths:
   for i,j in it.combinations(range(4),2):
    d,si,x=ed[i];e,sj,y=ed[j];v=si*sj*np.exp(1j*np.dot(k,y-x))/8
    out[pl,d,e]+=v;out[pl,e,d]-=v.conjugate()
 return out # color epsilon(a,b,c); incoming gauge a,-k; outgoing b,+k
def wil3(k):
 out=np.zeros((4,4,4,3,3),complex) # ext dir, internal μν, internal colors; ext color3
 labels_sign=[0,-1,1]
 for ed in wpaths:
  for inds in it.combinations(range(4),3):
   for pm in it.permutations(range(3)):
    epart=[ed[0]]*3
    for m,i in enumerate(inds):epart[pm[m]]=ed[i]
    d0,d1,d2=[x[0] for x in epart]
    phase=np.prod([x[1]for x in epart])*np.exp(1j*np.dot(k,epart[2][2]-epart[1][2]))/2
    for a,b in it.product(range(3),repeat=2):
     cols=[2,a,b];out[d0,d1,d2,a,b]+=phase*eps3(*[cols[pm[m]]for m in range(3)])
 return out
def K1(k,b,e,f2):
 M=blank();si,c=EXT[e]
 if si>=2:return M
 fs=np.einsum('mij,muv->uvij',Fspin,f2)
 for mu,nu,a,z in it.product(range(4),range(4),range(3),range(3)):
  v=(2*fs[mu,nu,b,0]*(si==0)+fs[mu,nu,0,0]*(si==b))/3
  M[gidx(mu,a),gidx(nu,z)]=.5j*v*eps3(a,z,c)
 return M
def B1g(k,aa,e,f2,w3):
 M=blank();si,c=EXT[e]
 if si<2:return M
 gm=np.array([[[sum(G[r]@G[t]*flinear(sign*k)[m,mu]for m,(r,t) in enumerate(planes))for mu in range(4)]][0]for sign in [-1,1]])
 dm=np.array([[sp1(np.zeros(4),sign*k,mu)for mu in range(4)]for sign in [-1,1]])
 for mu,nu,a,z in it.product(range(4),range(4),range(3),range(3)):
  v=2*((gm[0,mu]@dm[1,nu])[aa,si]*AD[z,a,c]+(gm[1,nu]@dm[0,mu])[aa,si]*AD[a,z,c])
  # ext direction derivative of Wilson cubic E2 sign minus E, sym averaging log tangent no O(A) for const spin.
  v+=sum(G[r,aa,si]*w3[r,mu,nu,a,z]for r in range(4))
  M[gidx(mu,a),gidx(nu,z)]=-1j*v
 return M
def B1s(k,aa,e):
 M=blank();es,ec=EXT[e];cache={}
 for ps in [0,1,-1]:
  for pg in [0,1,-1]:
   for nu in range(4):cache[ps,pg,nu]=C@sp1(ps*k,pg*k,nu)
 for ex in range(3):
  rest=[i for i in range(3)if i!=ex]
  for ss in [(-1,1),(1,-1)]:
   mom=[0,0,0];mom[rest[0]]=ss[0];mom[rest[1]]=ss[1]
   for si,sj,a,b in it.product(range(4),range(4),range(3),range(3)):
    spin=[es]*3;color=[ec]*3
    spin[rest[0]]=si;spin[rest[1]]=sj;color[rest[0]]=a;color[rest[1]]=b
    if sum(1 if x<2 else -1 for x in spin)%4!=3:continue
    o,l,r=spin;co,cl,cr=color
    fc=AD[co,cl,cr]
    if fc==0:continue
    v=sum(G[nu,aa,o]*cache[mom[2],mom[0],nu][l,r]*2*np.cos(mom[0]*k[nu]/2)for nu in range(4))*fc
    v*=(-1j/4)*(-1)**ex*(1 if ss[0]==-1 else -1)
    if v==0:continue
    ins=[rest[ss.index(-1)],rest[ss.index(1)]]
    for t,u in it.product([0,1],repeat=2):
     M[sidx(spin[ins[0]],color[ins[0]],t),sidx(spin[ins[1]],color[ins[1]],u)]+=v
 return M
def B2s(k,aa):
 M=blank();ca={};cb={};cc={}
 def d2sp(ps,pg,pa,nu,mu):
  key=ps,pg,pa,nu,mu
  if key not in ca:
   p=ps*k;n=pg*k;m=pa*k
   ca[key]=C@ordsp2(p,n,m,nu,mu);cb[key]=C@ordsp2(p,m,n,mu,nu)
   cc[key]=C@spseag(p,n,m,nu) if nu==mu else np.zeros((4,4))
  return ca[key],cb[key],cc[key]
 cache={}
 for ps in [0,1,-1]:
  for pg in [0,1,-1]:
   for mu in range(4):cache[ps,pg,mu]=C@sp1(ps*k,pg*k,mu)
 for ins in range(3):
  rest=[j for j in range(3)if j!=ins]
  for perm in [(0,1),(1,0)]:
   for sg in [-1,1]: # internal spin momentum sg*k, gauge opposite
    mom=[0,0,0];mom[ins]=sg
    for si,c,mu,b in it.product(range(4),range(3),range(4),range(3)):
     spin=[0,0,0];color=[0,0,0];spin[ins]=si;color[ins]=c
     for j,e in zip(rest,perm):spin[j],color[j]=EXT[e]
     if sum(1 if x<2 else -1 for x in spin)%4!=3:continue
     o,l,r=spin;co,cl,cr=color;v=0j
     for nu in range(4):
      if G[nu,aa,o]==0:continue
      u,w,z=d2sp(mom[2],mom[0],-sg,nu,mu)
      AB=AD[co]@AD[b];BA=AD[b]@AD[co]
      vv=u[l,r]*AB[cl,cr]+w[l,r]*BA[cl,cr]+z[l,r]*(AB+BA)[cl,cr]/2
      vv*=2*np.cos(mom[0]*k[nu]/2)
      if nu==mu:
       # sym tangent left+right endpoint -> i sin(lν/2)[A, X]
       vv+=1j*np.sin(mom[0]*k[nu]/2)*sum(eps3(b,co,d)*AD[d,cl,cr]for d in range(3))*cache[mom[2],mom[0]-sg,mu][l,r]
      v+=G[nu,aa,o]*vv
     # move two ext spin to front, ext θ order 0,1; one internal ψ; gauge even
     v*=(-1j/4)*(-1)**(2-ins)* (1 if perm==(0,1)else -1)
     if v==0:continue
     for t in [0,1]:
      a=sidx(si,c,t);b0=gidx(mu,b)
      if sg==-1:M[a,b0]+=v
      else:M[b0,a]+=v
 return M
def evaluate(k):
 C0=cov(k);rr=R0();v1=[V1(k,e)for e in range(2)];v2=V2(k)
 f2=F2_geom(k);w3=wil3(k);tot=np.zeros(6,complex)
 for a,b in [(0,1),(1,0)]:
  w=-up[a,b]/4;bb=B0(k,a);kk=K0(k,b)
  b1=[B1g(k,a,e,f2,w3)+B1s(k,a,e)for e in range(2)]
  k1=[K1(k,b,e,f2)for e in range(2)];b2=B2s(k,a)
  def src(e,j):return [j,e+2] # η source then θ
  for e in range(2):
   f=1-e
   tot[0]+=w*cyc([b1[e],k1[f],rr],[src(e,0),src(f,1),[]],C0)
   tot[1]+=w*cyc([b1[e],kk,rr,v1[f]],[src(e,0),[1],[],[f+2]],C0)
   tot[2]+=w*cyc([bb,k1[e],rr,v1[f]],[[0],src(e,1),[],[f+2]],C0)
  tot[3]+=w*cyc([bb,kk,rr,v1[0],v1[1]],[[0],[1],[],[2],[3]],C0)
  tot[4]+=w*cyc([bb,kk,rr,v2],[[0],[1],[],[2,3]],C0)
  tot[5]+=w*cyc([b2,kk,rr],[[0,2,3],[1],[]],C0)
 return 2*tot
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
def Lgpath(p,ks,mu,c):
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
Lgslow=Lgpath
def Lgpath(p,ks,mu,c):
 f=np.exp(1j*(p@P_X.T))
 for k in ks:f*=(-1j*c)*(np.exp(1j*k@midlists[mu].T)@termats[mu])
 return (f@P_mat).reshape(-1,4,4)



def geom2_gen(k,p):
 out=np.zeros((6,4,4),complex)
 for pl,ppaths in enumerate(clpaths):
  for ed in ppaths:
   for i,j in it.combinations(range(4),2):
    d,si,x=ed[i];e,sj,y=ed[j]
    out[pl,d,e]+=si*sj*np.exp(1j*(k@x+p@y))/8
    out[pl,e,d]-=si*sj*np.exp(1j*(p@x+k@y))/8
 return out
# same projection proj[m,dir,tangentSpin,rootSpin] as certified master, but this contains -G and 1/3 etc
# Lg0 = F1_m(p,dir)*cos(p_dir/2) * proj[m,dir]; Lg1 = F2 geom(k,p)*cos + F1(k+p)*i/2 sin.
def Lg0p(p):
 fl=flinear(p)
 return np.einsum('md,d,mdij->ij',fl,np.cos(p/2),proj)
def Lg1p(p,k,mu):
 f2=geom2_gen(k,p);fl=flinear(p+k)
 return np.einsum('md,d,mdij->ij',f2[:,mu,:],np.cos(p/2),proj)+np.einsum('m,mij->ij',fl[:,mu]*(.5j*np.sin(p[mu]/2)),proj[:,mu])
def Le0p(p):
 a=np.zeros((4,4),complex);a[2:,0]=-4/3*D0(p[None,:])[0,0,2:]
 return a
def Le1p(p,k,mu):
 a=np.zeros((4,4),complex);a[2:,0]=-4/3*sp1(p,k,mu)[0,2:]
 return a
def D0_mark(k):
 M=blank()
 for sg in [-1,1]:
  lg=Lg0p(sg*k);le=Le0p(sg*k)
  for i,j,c,chi0,chi1 in it.product(range(4),range(4),range(3),[0,1],[0,1]):
   val=.5*(lg[i,j]-(le[i,j] if chi0==0 else 0)) # Tr=-.5, X² phase=-1
   if sg==-1:M[sidx(i,c,chi0),sidx(j,c,chi1)]+=val
   else:M[sidx(j,c,chi1),sidx(i,c,chi0)]-=val
 return M
def D1_mark(k,e):
 M=blank();es,ec=EXT[e]
 for sg in [-1,1]:
  for mu,a in it.product(range(4),range(3)):
   kg=sg*k
   # tangent ext, root internal -sg*k
   lg=Lg1p(np.zeros(4),kg,mu);le=Le1p(np.zeros(4),kg,mu)
   for j,c,chi0 in it.product(range(4),range(3),[0,1]):
    val=.5*(lg[es,j]-le[es,j])*AD[a,c,ec]
    if sg==1:M[sidx(j,c,chi0),gidx(mu,a)]+=val
    else:M[gidx(mu,a),sidx(j,c,chi0)]+=val
   # tangent internal -sg*k, root ext; move odd ext first yields -
   lg=Lg1p(-kg,kg,mu);le=Le1p(-kg,kg,mu)
   for i,c,chi0 in it.product(range(4),range(3),[0,1]):
    val=-.5*(lg[i,es]-(le[i,es] if chi0==0 else 0))*AD[a,ec,c]
    if sg==1:M[sidx(i,c,chi0),gidx(mu,a)]+=val
    else:M[gidx(mu,a),sidx(i,c,chi0)]+=val
 return M
p=np.array([.2,.5,-.3,.7]);k=np.array([.8,-.7,.9,.5])
print('Lg0 max diff',np.max(abs(Lg0p(p)-Lgpath(p[None,:],[],0,1)[0])))
for mu in range(4):
 print('Lg1 general color diff',mu,np.max(abs((-1j)*Lg1p(p,k,mu)-Lgpath(p[None,:],[k[None,:]],mu,1)[0])))
assert np.max(abs(Lg0p(p)-Lgpath(p[None,:],[],0,1)[0]))<1e-13
for mu in range(4):assert np.max(abs((-1j)*Lg1p(p,k,mu)-Lgpath(p[None,:],[k[None,:]],mu,1)[0]))<1e-13
def evalDR(k):
 C0=cov(k);rr=R0();v1=[V1(k,e)for e in [0,1]]
 a=cyc([D0_mark(k),rr,v1[0],v1[1]],[[],[],[2],[3]],C0)
 b=sum(cyc([D1_mark(k,e),rr,v1[1-e]],[[e+2],[],[3-e]],C0)for e in [0,1])
 return 2*np.array([a,b]) # output Rtrace=+.5 ψ0 ψdotv
for n in [int(x) for x in sys.argv[1:]] or [2,4,6]:
 total=np.zeros(2,complex)
 for k in (np.array(list(it.product(range(n),repeat=4)))+.5)*2*pi/n-pi:
  total+=evalDR(k)
 print('N',n,'ordinary D,R 1PI pieces',total/n**4,'sum',total.sum()/n**4,flush=True)
