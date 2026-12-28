"""Directed symmetric exchange wrap correction, complete 4-axis mixed response jets and actual gauge Ward checks. Structural first-Wilson-step lifted moment fixture only."""
import itertools, math, sys, numpy as np
L=3;J=6;kap_num=kap_den=1
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
assert n%2==0
down=lambda x: np.nextafter(x,-np.inf)
up=lambda x: np.nextafter(x,np.inf)
I=lambda x:(np.asarray(x,dtype=np.float64),np.asarray(x,dtype=np.float64))
def A(a,b):return down(a[0]+b[0]),up(a[1]+b[1])
def N(a):return -a[1],-a[0]
def S(a,b):return A(a,N(b))
def M(a,b):
    p=a[0]*b[0];q=a[0]*b[1];r=a[1]*b[0];s=a[1]*b[1]
    return down(np.minimum(np.minimum(p,q),np.minimum(r,s))),up(np.maximum(np.maximum(p,q),np.maximum(r,s)))
def D(a,b):
    if np.any((b[0]<=0)&(b[1]>=0)):raise ValueError("zero-containing denominator")
    return M(a,(down(1/b[1]),up(1/b[0])))
def sq(a):
    p=a[0]*a[0];q=a[1]*a[1]
    return np.where((a[0]<=0)&(a[1]>=0),0,np.maximum(0,down(np.minimum(p,q)))),up(np.maximum(p,q))
def pospow(a,k):
    assert np.all(a[0]>=0)
    z=I(1)
    for _ in range(k):z=M(z,a);z=(np.maximum(0,z[0]),z[1])
    return z
def stack(a,axis):return np.stack([x[0] for x in a],axis=axis),np.stack([x[1] for x in a],axis=axis)
def get(a,i):return a[0][i],a[1][i]
def isum(a,axis=None):
    # Binary64 additions: conservative gamma_n using actual number of summed
    # positions, plus subnormal absolute allowance.  No assumption of numpy's
    # pairwise summation improvement; every endpoint is already directed.
    lo,hi=a
    if axis is None: count=lo.size
    else:
        axes=(axis,) if isinstance(axis,int) else axis
        count=math.prod(lo.shape[i] for i in axes)
    gamma=up(4*count*2.0**-53)
    al=np.sum(np.abs(lo),axis=axis);ah=np.sum(np.abs(hi),axis=axis)
    el=up(up(gamma*up(al))+up(8*count*np.nextafter(0.,1.)))
    eh=up(up(gamma*up(ah))+up(8*count*np.nextafter(0.,1.)))
    return down(np.sum(lo,axis=axis)-el),up(np.sum(hi,axis=axis)+eh)
def where(mask,a,b):return np.where(mask,a[0],b[0]),np.where(mask,a[1],b[1])
def divint(a,k):return D(a,I(k))
def ataninv(k):
    u=D(I(1),I(k));v=sq(u);z=I(0);t=u
    for j in range(30):
        term=divint(t,2*j+1);z=A(z,term if j%2==0 else N(term));t=M(t,v)
    e=up(t[1]/61);return A(z,(-e,e))
PI=S(M(I(16),ataninv(5)),M(I(4),ataninv(239)))
def trig(x,cos):
    assert np.max(np.abs(x[0]))<=4 and np.max(np.abs(x[1]))<=4
    xx=sq(x);term=I(1) if cos else x;z=term
    for j in range(1,29):
        a=2*j-1 if cos else 2*j
        term=divint(M(N(term),xx),a*(a+1)); z=A(z,term)
    a=57 if cos else 58
    u=divint(M(N(term),xx),a*(a+1));e=up(np.maximum(np.abs(u[0]),np.abs(u[1])))
    return A(z,(-e,e))

from collections import defaultdict
# complex interval and dual interval helpers
cr=lambda a:(a,I(0))
ci=lambda a:(I(0),a)
def ca(a,b):return A(a[0],b[0]),A(a[1],b[1])
def cn(a):return N(a[0]),N(a[1])
def csub(a,b):return ca(a,cn(b))
def cm(a,b):return S(M(a[0],b[0]),M(a[1],b[1])),A(M(a[0],b[1]),M(a[1],b[0]))
def cs(a,b):return M(a[0],b),M(a[1],b)
def cj(a):return a[0],N(a[1])
def cf(a,idx):return get(a[0],idx),get(a[1],idx)
def cwhere(mask,a,b):return where(mask,a[0],b[0]),where(mask,a[1],b[1])
def csum(a,axis=None):return isum(a[0],axis),isum(a[1],axis)
def cstack(a,axis):return stack([z[0] for z in a],axis),stack([z[1] for z in a],axis)
def cshape(a,shape):return tuple(tuple(z.reshape(shape) for z in w) for w in a)
base2=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]
mi=[(0,a,b,0) for a,b in base2]+[(1,a,b,0) for a,b in base2[:6]]+[(0,a,b,1) for a,b in base2[:6]]
miidx={a:i for i,a in enumerate(mi)}
def pairs(a):
 return [(miidx[b],miidx[tuple(x-y for x,y in zip(a,b))],math.prod(math.comb(x,y) for x,y in zip(a,b))) for b in mi if all(y<=x for x,y in zip(a,b))]
def e4(j):return tuple(int(k==j) for k in range(4))
def pjet(s,co,scale,kind):
 # sin first derivative pattern for ph or qhat; or cosine box derivative
 z=[]
 for alpha in mi:
  d=sum(alpha)
  if d==0:z.append(s);continue
  nz=[j for j,a in enumerate(alpha) if a]
  if len(nz)>1:z.append(I(np.zeros_like(s[0])));continue
  k=nz[0]
  if kind=='sin':
   v=[None,co, N(s), N(co)][d] # s=2 sin, co=2 cos, multiply (1/(2scale))^d
   z.append(M(D(v,I((2*scale)**d)),I(np.eye(4)[k])))
  else:
   raise ValueError()
 return tuple(z)
def jc(v):return (v,)+(I(0),)*(len(mi)-1)
def ja(a,b):return tuple(A(x,y) for x,y in zip(a,b))
def jn(a):return tuple(N(x) for x in a)
def js(a,b):return ja(a,jn(b))
def jm(a,b):
 v=[]
 for alpha in mi:
  z=I(0)
  for j,k,m in pairs(alpha):z=A(z,M(I(m),M(a[j],b[k])))
  v.append(z)
 return tuple(v)
def jd(a,b):
 v=[]
 for i,alpha in enumerate(mi):
  z=a[i]
  for j,k,m in pairs(alpha):
   if j==0:continue
   z=S(z,M(I(m),M(b[j],v[k])))
  v.append(D(z,b[0]))
 return tuple(v)
def jpow(a,k):
 z=jc(I(1))
 for _ in range(k):z=jm(z,a)
 return z
def jget(a,i):return tuple(get(z,i) for z in a)
def jstack(a,axis):return tuple(stack([z[j] for z in a],axis) for j in range(len(mi)))
def jsum(a,axis):return tuple(isum(z,axis) for z in a)
def jwhere(mask,a,b):return tuple(where(mask,x,y) for x,y in zip(a,b))
def jcomp(a,j):
 return jget(a,(slice(None),j))
def complex_apply(mat,c):
 # matrix shape (p,alias?,out,in), c shape (p,in,2)
 if mat[0].ndim==4:
  cc=cshape(c,(c[0][0].shape[0],1,1,4,2))
 else:cc=cshape(c,(c[0][0].shape[0],1,4,2))
 m=(mat[0][...,None],mat[1][...,None])
 return csum(cs(cc,m),axis=-2)
def powers(base,k):
 out={0:cr(I(np.ones_like(base[0][0])))}
 for j in range(1,k+1):out[j]=cm(out[j-1],base);out[-j]=cj(out[j])
 return out
def phase(pows,exponents):
 z=cr(I(1))
 for i,r in enumerate(exponents):
  if r:z=cm(z,cf(pows[int(r)],(...,i)))
 return z
# exact source rows
def cl(i,j):
 out=defaultdict(lambda:[0,0])
 A0=lambda x,k:-x[1] if k==0 else -x[2] if k==3 else 0
 for si,sj in itertools.product([-1,1],repeat=2):
  x=[0]*4;pref=0;lst=[]
  for k,s in [(i,si),(j,sj),(i,-si),(j,-sj)]:
   if s==1:
    low=x.copy();th=pref;pref+=A0(low,k);x[k]+=1
   else:
    x[k]-=1;low=x.copy();pref-=A0(low,k);th=pref
   lst.append((k,s,low,th))
  for k,s,low,th in lst:
   r=tuple(2*low[a]+int(a==k) for a in range(4));w=s*si*sj
   out[k,r][0]+=2*w;out[k,r][1]+=2*w*(2*th-pref)
 return out
def addrow(a,b,sg=1):return {k:[a.get(k,[0,0])[j]+sg*b.get(k,[0,0])[j] for j in range(2)] for k in a.keys()|b.keys()}
row=addrow(cl(0,1),cl(2,3));r2=addrow(cl(0,2),cl(1,3),-1)
assert all(v[1]==0 for v in r2.values())
row={k:[row.get(k,[0,0])[0],r2.get(k,[0,0])[0]] for k in row.keys()|r2.keys()};row={k:v for k,v in row.items() if any(v)}
def source(powers):
 Np=powers[0][0][0].shape[0];c=[[cr(I(np.zeros((Np,2)))) for i in range(4)] for r in range(len(mi))]
 for (i,r),v in row.items():
  z=phase(powers,[-x for x in r])
  z=cs(cshape(z,(Np,1)),I(v))
  c[0][i]=ca(c[0][i],z)
  for l,alpha in enumerate(mi[1:],1):
   v=Fr(math.prod(r[j]**e for j,e in enumerate(alpha)),2**sum(alpha))
   # (-i)^(j+k) exact
   m=sum(alpha)%4;val=Fri(v if m<2 else -v)
   c[l][i]=ca(c[l][i],cm(z,cr(val) if m%2==0 else ci(N(val))))
 return [cstack(a,1) for a in c]
aliases=np.array(list(itertools.product([-1,0,1],repeat=4)))
kap=I(1)
def response(pi):
 Np=len(pi);p=M(PI,D(I(2*pi),I(n)));k=D(A((p[0][:,None,:],p[1][:,None,:]),M(I(2*aliases[None,:,:]),PI)),I(L))
 cp=trig(D(p,I(2)),True);sp=trig(D(p,I(2)),False)
 cp=where(np.abs(pi)==n//2,I(0),cp);sp=where(pi==0,I(0),sp)
 ck=trig(D(k,I(2)),True);sk=trig(D(k,I(2)),False)
 zker=(pi[:,None,:]==0)&(aliases[None,:,:]==0);sk=where(zker,I(0),sk)
 ph=M(I(2),sp);qh=M(I(2),sk)
 phj=pjet(ph,M(I(2),cp),1,'sin');qhj=pjet(qh,M(I(2),ck),L,'sin')
 phj=tuple((v[0][:,None,:],v[1][:,None,:]) for v in phj)
 ratio=jd(phj,jwhere(zker,jc(I(1)),qhj));rr=[I(L)]
 for alpha in mi[1:]:
  nz=[j for j,a in enumerate(alpha) if a]
  rr.append(M(D(I(1-L**2),I(12*L)),I(np.eye(4)[nz[0]])) if len(nz)==1 and sum(alpha)==2 else I(0))
 ratio=jwhere(zker,tuple(rr),ratio)
 cosk=trig(k,True);sink=trig(k,False)
 box=[D(A(I(1),M(I(2),cosk)),I(3))]
 for alpha in mi[1:]:
  d=sum(alpha);nz=[j for j,a in enumerate(alpha) if a]
  if len(nz)>1:box.append(I(np.zeros_like(cosk[0])));continue
  v=[None,N(sink),N(cosk),sink][d]
  box.append(M(D(M(I(2),v),I(3*L**d)),I(np.eye(4)[nz[0]])))
 box=tuple(box)
 # exact zeros of centered L-box; derivative remains nonzero but J>=4.
 box=(where((pi[:,None,:]==0)&(aliases[None,:,:]!=0),I(0),box[0]),*box[1:])
 bp=jc(I(1))
 for j in range(4):bp=jm(bp,jpow(jget(box,(slice(None),slice(None),j)),J))
 f=jm(ratio,tuple((z[0][:,:,None],z[1][:,:,None]) for z in bp))
 den=jsum(jm(qhj,qhj),2)
 zero=np.all(zker,axis=2);den=jwhere(zero,jc(I(1)),den)
 di=jd(jc(I(1)),den)
 G=ja(jc(kap),jd(jsum(jm(jm(f,f),tuple((z[0][:,:,None],z[1][:,:,None]) for z in di)),1),jc(I(L**4))))
 E=jd(jc(I(1)),G);phj=tuple((z[0][:,0,:],z[1][:,0,:]) for z in phj)
 Ep=jm(E,phj);rho=jsum(jm(Ep,phj),1);pz=np.all(pi==0,axis=1)
 rho=jwhere(pz,jc(I(1)),rho)
 lam=jd(Ep,tuple((z[0][:,None],z[1][:,None]) for z in rho))
 K=jstack([jstack([js(jget(E,(slice(None),i)) if i==j else jc(I(0)),jm(jget(Ep,(slice(None),i)),jget(lam,(slice(None),j)))) for j in range(4)],1) for i in range(4)],1)
 # El alias gauge distribution
 num=jm(bp,di);Z=jsum(jm(bp,num),1)
 El=jd(num,tuple((z[0][:,None],z[1][:,None]) for z in Z))
 alpha=jd(jm(f,tuple((z[0][:,:,None],z[1][:,:,None]) for z in di)),jc(I(L**4)))
 # A_l[i,j] = alpha_i K_ij + qh_i El lambda_j
 mat=jstack([jstack([ja(jm(jget(alpha,(slice(None),slice(None),i)),tuple((z[0][:,None],z[1][:,None]) for z in jget(K,(slice(None),i,j)))) ,jm(jm(jget(qhj,(slice(None),slice(None),i)),El),tuple((z[0][:,None],z[1][:,None]) for z in jget(lam,(slice(None),j))))) for j in range(4)],2) for i in range(4)],2)
 # Override harmonic exact analytic A0, derivative zero, K0 order>=2.
 target=np.zeros((Np,81,4,4));target[:,40,:,:]=np.eye(4)/L
 mat=list(mat);mat[0]=where(pz[:,None,None,None],I(target),mat[0])
 for j in [1,2]:mat[j]=where(pz[:,None,None,None],I(0),mat[j])
 # Harmonic exact second derivatives by Q1 A0=I-K0; principal filter reciprocal
 # f_i^-1=L^-1[1+c J |p|²+c p_i²], with c=(L²-1)/(24 L²).
 c0=D(I(L**2-1),I(24*L**2))
 K2={}
 for l,alpha in enumerate(mi[1:],1):
  idx=[j for j,n0 in enumerate(alpha) for _ in range(n0)]
  if len(idx)!=2:
   mat[l]=where(pz[:,None,None,None],I(0),mat[l]);continue
  j,k=idx;z=np.zeros((Np,4,4));m=I(np.zeros((Np,81,4,4)))
  for i in range(4):
   for r in range(4):
    val=2*int(i==r)*int(j==k)-int(i==j)*int(r==k)-int(i==k)*int(r==j)
    z[:,i,r]=val
    af=D(S(M(c0,I(int(i==r)*(2*J*int(j==k)+2*int(i==j)*int(i==k)))),I(val)),I(L))
    m[0][:,40,i,r]=af[0];m[1][:,40,i,r]=af[1]
  K2[l]=I(z);mat[l]=where(pz[:,None,None,None],m,mat[l])
 mat=tuple(mat)
 K=tuple(where(pz[:,None,None],K2.get(j,I(0)),z) for j,z in enumerate(K))
 # Verify full actual stationary column identity and both differentiated identities.
 for i in range(4):
  for j in range(4):
   qa=jsum(jm(jget(f,(slice(None),slice(None),i)),jget(mat,(slice(None),slice(None),i,j))),1)
   rhs=js(jc(I(1 if i==j else 0)),jget(K,(slice(None),i,j)))
   for diff in js(qa,rhs):assert np.all(diff[0]<=0) and np.all(diff[1]>=0),('Q1 A0 identity',i,j)

 pw=powers((cp,sp),4);kw=powers((ck,sk),56)
 c=source(pw)
 U=[];R=[]
 for alpha in mi:
  u=complex_apply(mat[0],c[miidx[alpha]]);r=complex_apply(K[0],c[miidx[alpha]])
  for j,k,m in pairs(alpha):
   if j==0:continue
   u=ca(u,cs(complex_apply(mat[j],c[k]),I(m)));r=ca(r,cs(complex_apply(K[j],c[k]),I(m)))
  U.append(u);R.append(r)
 # residual at coarse basepoint: multiply exact coarse midpoint phase
 phasep=cshape((cp,sp),(Np,4,1));pj=[]
 for alpha in mi:
  m=sum(alpha)%4;v=((-1)**(int(m>=2)))*np.prod([np.eye(4)[j]**e for j,e in enumerate(alpha)],axis=0)/(2**sum(alpha))
  val=I(v[None,:,None]);pj.append(cm(phasep,cr(val) if m%2==0 else ci(val)))
 R=jcprod(pj,R);cb=jcprod(pj,c)
 return U,R,cb,mat,c,f,qhj,bp,di,phj

from fractions import Fraction as Fr
def Fri(x):
 v=float(x);q=Fr.from_float(v)
 return I(v) if q==x else ((np.asarray(np.nextafter(v,-np.inf)),np.asarray(v)) if q>x else (np.asarray(v),np.asarray(np.nextafter(v,np.inf))))
def jcprod(a,b):
 v=[]
 for alpha in mi:
  z=cr(I(0))
  for j,k,m in pairs(alpha):z=ca(z,cs(cm(a[j],b[k]),I(m)))
  v.append(z)
 return v
def jcz(shape):return [(I(np.zeros(shape)),I(np.zeros(shape))) for _ in mi]
def jca(a,b):return [ca(x,y) for x,y in zip(a,b)]
def jcs(a,b):return [cs(x,b) for x in a]

# Symbolic separable exact integer/rational frame/line expectation compiler
from fractions import Fraction as Fr
from collections import defaultdict
from functools import lru_cache
import itertools as it
L=3;J=6;nD=55
wx={0:1}
for _ in range(J):
 z=defaultdict(int)
 for x,m in wx.items():
  for j in [-1,0,1]:z[x+j]+=m
 wx=dict(z)
wd={x:1 for x in range(-27,28)}
dist={'W':wx,'D':wd}
z4=(0,0,0,0);ey=((0,0),(1,0),(0,1))
def inc(a,i,n=1):z=list(a);z[i]+=n;return tuple(z)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def clean(d):return {k:v for k,v in d.items() if v}
@lru_cache(None)
def dm(distname,u):
 w=dist[distname];return Fr(sum(m*x**u for x,m in w.items()),sum(w.values()))
# factor key: (kind,distribution,u,v,shift) with kind X/Z/L/T/N (=x phase,z phase,line,ordered internal line,constant)
# return Laurent dict in e^{ik/2}
@lru_cache(None)
def factor(key):
 kind,D,u,v,shift=key
 w=dist[D];z=defaultdict(int);Xden=sum(w.values());Zden=nD
 if kind=='X':
  for x,m in w.items():z[2*x+shift]+=m*x**u
  return {q:Fr(c,Xden)*dm('D',v) for q,c in z.items() if c}
 if kind=='Z':
  for x,m in wd.items():z[2*x+shift]+=m*x**v
  return {q:Fr(c,Zden)*dm(D,u) for q,c in z.items() if c}
 if kind=='N':return {shift:dm(D,u)*dm('D',v)}
 for x,m in w.items():
  for y in wd:
   weight=m*x**u*y**v;n=abs(y-x);s=(1 if y>x else -1)
   if not weight or not n:continue
   for r in range(n):
    q=2*(x+s*r)+s+shift
    z[q]+=weight*(s if kind=='L' else (2*r-n+1))
 return {q:Fr(c,Xden*Zden) for q,c in z.items() if c}
# separable expression keyed by four one-coordinate factors; exact outer Fr weight
def exsum(*xs):
 z=defaultdict(Fr)
 for d in xs:
  for k,v in d.items():z[k]+=v
 return clean(z)
def exscale(x,c):return clean({k:v*c for k,v in x.items()})
def exshift(x,i,n):
 if n==0:return x
 z=defaultdict(Fr)
 for k,v in x.items():
  kk=list(k);a=kk[i];kk[i]=a[:-1]+(a[-1]+n,);z[tuple(kk)]+=v
 return clean(z)
def Rterm(t,S,ax,az,D='W',kind='L'):
 return tuple((kind if j==t else 'Z' if j in S else 'X',D,ax[j],az[j],0) for j in range(4))
@lru_cache(None)
def Huni(D,alpha,t):
 z={}
 for S in it.chain.from_iterable(it.combinations([i for i in range(4) if i!=t],k) for k in range(4)):
  z[Rterm(t,S,alpha,z4,D)]=-Fr(math.factorial(len(S))*math.factorial(3-len(S)),24)
 return z
@lru_cache(None)
def Hcent(alpha,t):
 return exsum(Huni('W',alpha,t),exscale(Huni('W',z4,t),-math.prod(dm('W',u) for u in alpha)))
# background bases beta=0 affine local slopes,1 coarse y1 constant,2 coarse y2 constant.
# A_B uniform centered background frame polynomial in local x
a=Fr(-1,L*L)
AB=[{(1,1,0,0):a/2,(0,0,1,1):a/2},{(1,0,0,0):a*L},{(0,0,0,1):a*L}]
def bg(t,beta):
 # list (coef, transverse coord or None) for actual fine background link angle
 if beta==0:return [(a,1)] if t==0 else [(a,2)] if t==3 else []
 return [(a*L,None)] if (beta==1 and t==0) or (beta==2 and t==3) else []
def segmentP(t,r,beta):
 # list (coef, xp,zp)
 terms=[]
 for c,nu in bg(t,beta):
  xp=inc(z4,nu) if nu is not None and r[nu]>r[t] else z4
  zp=inc(z4,nu) if nu is not None and r[nu]<r[t] else z4
  terms.append((c,xp,inc(zp,t)));terms.append((-c,inc(xp,t),zp))
 return terms
@lru_cache(None)
def Cuni(alpha,t,beta):
 z=defaultdict(Fr)
 for p in it.permutations(range(4)):
  r={j:i for i,j in enumerate(p)};S=set(p[:r[t]])
  for i in (0,3):
   for c,xp,zp in segmentP(i,r,beta):
    # -T between different axes
    if i!=t:z[Rterm(t,S,plus(alpha,xp),zp)]+=-c*Fr(1 if r[i]<r[t] else -1,24)
    # +B_z P, integrate x first; B_z is uniform first frame of the wave
    coef=c*Fr(1,24)*math.prod(dm('W',u) for u in plus(alpha,xp))
    if coef:
     for key,v in Huni('D',zp,t).items():z[key]+=coef*v
   # -T within same axis
   if i==t:
    for c,nu in bg(t,beta):
     xp=inc(z4,nu) if nu is not None and r[nu]>r[t] else z4
     zp=inc(z4,nu) if nu is not None and r[nu]<r[t] else z4
     z[Rterm(t,S,plus(alpha,xp),zp,kind='T')]+=-c*Fr(1,24)
  # -A_z R
  for zp,c in AB[beta].items():z[Rterm(t,S,alpha,zp)]+=-c*Fr(1,24)
 return clean(z)
@lru_cache(None)
def Ccent(alpha,t,beta):
 am=math.prod(dm('W',u) for u in alpha)
 ab=sum(c*math.prod(dm('W',u) for u in plus(alpha,z)) for z,c in AB[beta].items())
 return exsum(Cuni(alpha,t,beta),exscale(Cuni(z4,t,beta),-am),exscale(Huni('W',z4,t),ab))
# 6-var polynomial (relative x0..x3, coarse y1,y2)
pzero=(0,)*6
def mon(c=1,ix=None):
 r=inc(pzero,ix) if ix is not None else pzero
 return {r:Fr(c)}
def pa(*ps):
 z=defaultdict(Fr)
 for p in ps:
  for k,v in p.items():z[k]+=v
 return clean(z)
def pmul(p,q):
 z=defaultdict(Fr)
 for x,u in p.items():
  for y,v in q.items():z[plus(x,y)]+=u*v
 return clean(z)
def ps(p,c):return clean({k:v*c for k,v in p.items()})
def pshift(p,i):
 if i not in [1,2]:return p
 t=i+3;out=defaultdict(Fr)
 for r,v in p.items():
  for j in range(r[t]+1):
   k=list(r);k[t]=j;out[tuple(k)]+=v*math.comb(r[t],j)
 return clean(out)
HB={}
for beta in range(3):
 for x,c in AB[beta].items():HB[x+ey[beta]]=c
# moment of H or C with polynomial, returns dict y power -> separable expression
def merge(z,y,expr,c=1):
 z[y]=exsum(z.get(y,{}),exscale(expr,c))
def hmoment(poly,t,shift=0):
 out={}
 for r,c in poly.items():
  ex=Hcent(r[:4],t)
  if shift!=0:ex=exshift(ex,shift-1,2*L)
  merge(out,r[4:],ex,c)
 return out
def cmoment(poly,t,i=None):
 out={}
 for r,c in poly.items():
  for beta in range(3):
   ex=Ccent(r[:4],t,beta)
   # endpoint shifted field: e^{ip_i}; constant background y_j shifts by1 if i=j
   if i is not None:ex=exshift(ex,i,2*L)
   merge(out,plus(r[4:],ey[beta]),ex,c)
   if i in (1,2) and beta==i:merge(out,r[4:],ex,c)
 return out
def lmoment(poly,i,t,step):
 if i!=t:return {}
 out={}
 for r,c in poly.items():
  key=tuple(('X','W',r[j],0,2*step+1 if j==i else 0) for j in range(4))
  merge(out,r[4:],{key:Fr(1)},c)
 return out
def opadd(*ops):
 out={}
 for op in ops:
  for y,ex in op.items():merge(out,y,ex)
 return out
def opscale(op,c):return {y:exscale(ex,c) for y,ex in op.items()}
def basis(i,t):
 # output D1 and normalized D2 (quaternion derivative eps and eps²)
 H=HB;Hp=pshift(H,i);bi={}
 if i==0:bi=pa(mon(a,1),mon(a*L,4))
 if i==3:bi=pa(mon(a,2),mon(a*L,5))
 ZH=pa(Hp,ps(bi,-L));ZD=pa(H,ps(bi,L))
 D1=opadd(hmoment(ZH,t),opscale(hmoment(ZD,t,i+1),-1))
 # -Z_H C + Z_D C' ; no C3 mean terms
 D2=opadd(opscale(cmoment(ZH,t),-1),cmoment(ZD,t,i))
 # -(Z_H²/2+H²/6) H_A +(Z_D²/2+H'^2/6) H'_A
 P1=pa(ps(pmul(ZH,ZH),Fr(1,2)),ps(pmul(H,H),Fr(1,6)))
 P2=pa(ps(pmul(ZD,ZD),Fr(1,2)),ps(pmul(Hp,Hp),Fr(1,6)))
 D2=opadd(D2,opscale(hmoment(P1,t),-1),hmoment(P2,t,i+1))
 for r in range(L):
  Zr=pa(H,Hp,ps(bi,2*r-L+1))
  D1=opadd(D1,lmoment(Zr,i,t,r))
  P=pa(ps(pmul(Zr,Zr),Fr(1,2)),ps(pmul(bi,bi),Fr(1,6)))
  D2=opadd(D2,opscale(lmoment(P,i,t,r),-1))
  # scalar mean cos denominator correction (s/(2L²)) D0, D0 mean frame zero -> line.
  D2=opadd(D2,opscale(lmoment(mon(),i,t,r),dm('W',2)/Fr(2*L*L)))
 return D1,D2
@lru_cache(None)
def canon(key):
 p=clean(factor(key))
 if not p:return None,Fr(0)
 q=sorted(p.items());c=q[0][1]
 return tuple((j,v/c) for j,v in q),c
def compress(ex):
 out=defaultdict(Fr)
 for key,c in ex.items():
  kk=[]
  for f in key:
   g,z=canon(f);c*=z
   if not c:break
   kk.append(g)
  if c:out[tuple(kk)]+=c
 return clean(out)

# only mixed Q2, no quadratic frame required in forcing correction
def b1symbol(i,t):
 H=HB;Hp=pshift(H,i);bi={}
 if i==0:bi=pa(mon(a,1),mon(a*L,4))
 if i==3:bi=pa(mon(a,2),mon(a*L,5))
 ZH=pa(Hp,ps(bi,-L));ZD=pa(H,ps(bi,L))
 D1=opadd(hmoment(ZH,t),opscale(hmoment(ZD,t,i+1),-1))
 for r in range(L):
  Zr=pa(H,Hp,ps(bi,2*r-L+1))
  D1=opadd(D1,lmoment(Zr,i,t,r))
 return {y:compress(ex) for y,ex in D1.items()}
Ops={(i,t):b1symbol(i,t) for i,t in it.product(range(4),repeat=2)}
# constant gauge-frame mixed stationary response moments Hcent, weighted θ=x_i/L
Hop={(j,t):compress(hmoment(mon(Fr(1,L),0 if j==1 else 3),t)[(0,0)]) for j in [1,2] for t in range(4)}
# Directed Laurent factor tables and two momentum derivative jets
nf=n*L;fi=np.arange(-nf//2,nf//2);kk=M(PI,D(I(2*fi),I(nf)))
base=(trig(D(kk,I(2)),True),trig(D(kk,I(2)),False))
allf=set(f for z in Ops.values() for ex in z.values() for key in ex for f in key)|set(f for ex in Hop.values() for key in ex for f in key)
pows0=powers(base,max(abs(k) for f in allf for k,v in f))
FT={}
for f in allf:
 z=[(I(np.zeros(nf)),I(np.zeros(nf))) for j in range(3)]
 for k,v in f:
  p=cs(pows0[k],Fri(v))
  z[0]=ca(z[0],p);z[1]=ca(z[1],cm(ci(Fri(Fr(k,2*L))),p));z[2]=ca(z[2],cs(p,Fri(Fr(-k*k,4*L*L))))
 FT[f]=z
@lru_cache(None)
def inner(f,g):
 a,b=FT[f],FT[g]
 def m(i,j):return cm(cshape(a[i],(nf,1)),cshape(b[j],(1,nf)))
 return [m(0,0),m(1,0),m(0,1),m(2,0),m(1,1),m(0,2)]
@lru_cache(None)
def outer(f,g):
 return cm(cshape(FT[f][0],(nf,1,1,1)),cshape(FT[g][0],(1,1,1,nf)))
def eval_symbol(ex):
 groups=defaultdict(list)
 for (f0,f1,f2,f3),c in ex.items():groups[f0,f3].append((f1,f2,c))
 z=jcz((nf,nf,nf,nf))[:6]
 for (f0,f3),lst in groups.items():
  v=jcz((nf,nf))[:6]
  for f1,f2,c in lst:v=jca(v,jcs(inner(f1,f2),Fri(c)))
  v=[cm(outer(f0,f3),cshape(x,(1,nf,nf,1))) for x in v]
  z=jca(z,v)
 return z

grid=np.array(list(itertools.product(np.arange(-n//2,n//2),repeat=4)));Ntot=len(grid)
findex=grid[:,None,:]+n*aliases[None,:,:]+nf//2;find=tuple(findex[:,:,i] for i in range(4))
batch=int(sys.argv[2]) if len(sys.argv)>2 else 32
def rcat(a):return tuple(np.concatenate([x[i] for x in a],axis=0) for i in range(2))
def ccat(a):return tuple(rcat([x[i] for x in a]) for i in range(2))
def jetcat(a,complex=True):return [(ccat if complex else rcat)([x[j] for x in a]) for j in range(len(a[0]))]
allr=[]
for st in range(0,Ntot,batch):
 allr.append(response(grid[st:st+batch]))
print('all response derivative invariants passed',flush=True)
U,R,cb=[jetcat([r[j] for r in allr]) for j in [0,1,2]]
mat=jetcat([r[3] for r in allr],False);c=jetcat([r[4] for r in allr])
f,qh,bp,di,phj=[jetcat([r[j] for r in allr],False) for j in [5,6,7,8,9]]
# truncate jets by desired degree and exact convolution
def prodjet(a,b,order):
 v=[]
 for alpha in mi[:order]:
  z=cr(I(0))
  for j,k,m in pairs(alpha):z=ca(z,cs(cm(a[j],b[k]),I(m)))
  v.append(z)
 return v
def shiftjet(a,j,order):
 e=e4(j);return [a[miidx[plus(alpha,e)]] for alpha in mi[:order]]
def scalejet(v,c):return [cs(a,c) for a in v]
def conjjet(v):return [cj(a) for a in v]
def cjetcat(v,axis):return [cstack([z[i] for z in v],axis) for i in range(len(v[0]))]
def addin(v,w):return [ca(x,y) for x,y in zip(v,w)]
# assemble symbols and source moments for M0,M1,M2
out={};adj=[jcz((Ntot,81,2))[:3] for _ in range(4)];gadj=[[cr(I(np.zeros((Ntot,81,2)))) for t in range(4)] for j in [1,2]]
for (i,t),op in Ops.items():
 data=[cf(z,(slice(None),slice(None),t,slice(None))) for z in U[:6]]
 for y,ex in op.items():
  if not ex:continue
  sv=[cshape(cf(z,find),(Ntot,81,1)) for z in eval_symbol(ex)]
  q=[csum(z,1) for z in prodjet(sv,data,6)]
  key=(i,y)
  if key not in out:out[key]=jcz((Ntot,2))[:6]
  out[key]=addin(out[key],q)
  r=[cf(z,(slice(None),i,slice(None))) for z in R[:6]]
  if y!=(0,0):
   j=1 if y[0] else 2
   gadj[j-1][t]=ca(gadj[j-1][t],cm(cj(sv[0]),cshape(r[0],(Ntot,1,2))))
   r=[cm(ci(I(1)),v) for v in shiftjet(r,j,3)]
  else:r=r[:3]
  r=[cshape(z,(Ntot,1,2)) for z in r]
  adj[t]=addin(adj[t],prodjet(conjjet(sv),r,3))
 print('forcing symbol',i,t,flush=True)
# root-frame moment symbol m_C (only one scalar centered frame per coarse root)
mC=[jcz((Ntot,2))[:6] for j in [1,2]]
for (j,t),sym in Hop.items():
 sv=[cshape(cf(z,find),(Ntot,81,1)) for z in eval_symbol(sym)]
 data=[cf(z,(slice(None),slice(None),t,slice(None))) for z in U[:6]]
 mC[j-1]=addin(mC[j-1],[csum(z,1) for z in prodjet(sv,data,6)])
def outget(i,y):return out.get((i,y),jcz((Ntot,2))[:6])
Q=[];Qconst=[[],[]]
for i in range(4):
 z=outget(i,(0,0))[:3]
 for j in [1,2]:
  q=outget(i,ey[j])
  z=addin(z,[cm(ci(I(1)),v) for v in shiftjet(q,j,3)])
  Qconst[j-1].append(q[0])
 Q.append(z)
Q=cjetcat(Q,1);Qconst=[cstack(v,1) for v in Qconst]
# complete F fine/auxiliary jets of first order, and constant forcing values
phase0=powers((trig(D(M(PI,D(I(2*grid),I(n))),I(2)),True),trig(D(M(PI,D(I(2*grid),I(n))),I(2)),False)),2)
# exact phase jets coarse basepoint e^{ip_i/2}, e^{ip_i}
def pphase(power):
 z=phase0[power]
 return [z]+[cm(ci(I(power/2*np.eye(4)[j])),z) for j in [1,2]]
Eph=pphase(1);Epi=pphase(2);dm0=[csub(Epi[0],cr(I(1))),Epi[1],Epi[2]]
# Wilson plaquette coefficients actual affine numerator common L^-2
wp=[]
for i,j in it.combinations(range(4),2):
 ei=np.eye(4,dtype=int)[i];ej=np.eye(4,dtype=int)[j]
 inds=[i,j,i,j];sg=[1,1,-1,-1];low=[np.zeros(4,dtype=int),ei,ej,np.zeros(4,dtype=int)]
 delta=[2*low[r]+np.eye(4,dtype=int)[inds[r]] for r in range(4)]
 pp=np.zeros((4,3),dtype=int)
 for r in range(4):
  if inds[r]==0:pp[r]=-sg[r]*np.array([low[r][1],1,0])
  if inds[r]==3:pp[r]=-sg[r]*np.array([low[r][2],0,1])
 P=pp.sum(axis=0);cc=np.array([pp[:r].sum(axis=0)-pp[r+1:].sum(axis=0) for r in range(4)])
 for r,s in it.product(range(4),repeat=2):
  if r==s:continue
  M0=(P*np.sign(s-r)+cc[r]-cc[s])*sg[r]*sg[s]
  if np.any(M0):wp.append((inds[r],inds[s],delta[r],delta[s],M0))
k=M(PI,D(I(2*(grid[:,None,:]+n*aliases[None,:,:])),I(n*L)));kw=powers((trig(D(k,I(2)),True),trig(D(k,I(2)),False)),4)
F=[jcz((Ntot,81,2))[:3] for i in range(4)];gW=[[cr(I(np.zeros((Ntot,81,2)))) for t in range(4)] for j in [1,2]]
for i,j,x,y,M0 in wp:
 phs=cshape(phase(kw,x-y),(Ntot,81,1));phasej=[phs]+[cm(ci(Fri(Fr(int(x[l]-y[l]),2*L))),phs) for l in [1,2]]
 u=[cf(z,(slice(None),slice(None),i,slice(None))) for z in U[:6]];z=scalejet(u[:3],I(M0[0]))
 for l in [1,2]:
  z=addin(z,scalejet([csub(cm(ci(I(L)),d),cs(v,I(x[l]/2))) for d,v in zip(shiftjet(u,l,3),u[:3])],I(M0[l])))
  gW[l-1][j]=ca(gW[l-1][j],cs(cm(phs,u[0]),I(M0[l]*L**3)))
 F[j]=addin(F[j],scalejet(prodjet(phasej,z,3),I(L**2)))
# first noise transpose; rectangular adjoint already in adj
for i in range(4):
 z=prodjet(conjjet([cshape(cf(v,(slice(None),i)),(Ntot,1,1)) for v in Eph]),[cshape(cf(v,(slice(None),i,slice(None))),(Ntot,1,2)) for v in Q],3)
 ff=[cr(tuple(v[...,None] for v in get(q,(...,i)))) for q in f[:3]]
 F[i]=addin(F[i],addin(prodjet(ff,z,3),adj[i]))
 for j in [1,2]:
  z=cm(cshape(cj(cf(Eph[0],(slice(None),i))),(Ntot,1,1)),cshape(cf(Qconst[j-1],(slice(None),i,slice(None))),(Ntot,1,2)))
  gW[j-1][i]=ca(gW[j-1][i],ca(cs(z,tuple(v[...,None] for v in get(f[0],(...,i)))),gadj[j-1][i]))
F=cjetcat(F,2);gW=[cstack(v,2) for v in gW]
FC=scalejet([csum(v,1) for v in prodjet([cshape(cj(z),(Ntot,4,1)) for z in dm0],Q,3)],I(-1))
GC=[cn(csum(cm(cshape(cj(dm0[0]),(Ntot,4,1)),z),1)) for z in Qconst]
for i,j in [(0,1),(3,2)]:
 phasei=[cshape(cj(cf(v,(slice(None),i))),(Ntot,1)) for v in Epi];phasei[0]=ca(phasei[0],cr(I(1)))
 rr=[cf(z,(slice(None),i,slice(None))) for z in R[:6]]
 FC=addin(FC,prodjet(phasei,[cm(ci(I(1)),v) for v in shiftjet(rr,j,3)],3))
 GC[j-1]=ca(GC[j-1],cm(phasei[0],rr[0]))
print('complete affine force and constant adjoint rows',flush=True)
# Ward identity for constant forcing via q m = -G; m_A=2i ∂A0 h, m_C true centered frame moment
mA=[]
for j in [1,2]:
 vv=[]
 for alpha in mi[:6]:
  z=cr(I(0))
  for l,k,m in pairs(alpha):
   be=plus(mi[l],e4(0 if j==1 else 3));z=ca(z,cs(complex_apply(mat[miidx[be]],c[k]),I(m)))
  vv.append(cm(ci(I(2)),z))
 mA.append(vv)
def rjet(a):return [cr(v) for v in a[:6]]
def transpose0(j):
 return
Gf=[];Gc=[]
for Jj in [0,1]:
 a0=mA[Jj];cc=mC[Jj]
 # residual w = Q1 a - q c
 w=[csum(z,1) for z in prodjet([cr(tuple(v[...,None] for v in z)) for z in f[:6]],a0,6)]
 q=[ci(tuple(v[...,None] for v in z)) for z in phj[:6]]
 w=addin(w,scalejet(prodjet(q,[cshape(v,(Ntot,1,2)) for v in cc],6),I(-1)))
 # K_l = D_l I - qhat qhat^T, includes principal harmonic exact D=0
 den=jsum(jm(qh,qh),2)
 aa=prodjet([cr(tuple(v[:,:,None,None] for v in z)) for z in den[:6]],a0,6)
 qa=[csum(z,2) for z in prodjet([cr(tuple(v[...,None] for v in z)) for z in qh[:6]],a0,6)]
 aa=addin(aa,scalejet(prodjet([cr(tuple(v[...,None] for v in z)) for z in qh[:6]],[cshape(v,(Ntot,81,1,2)) for v in qa],6),I(-1)))
 G=scalejet(addin(scalejet(aa,I(L**4)),prodjet([cr(tuple(v[...,None] for v in z)) for z in f[:6]],[cshape(v,(Ntot,1,4,2)) for v in w],6)),I(-1))
 C0=[csum(z,1) for z in prodjet(conjjet(q),w,6)]
 Gf.append(G);Gc.append(C0)
 # actual constant forcing adjoint originally in basepoint Q2; map noise first transpose phases done above.
 # all independent true gauge-response identity intervals must contain zero
 for z in [csub(G[0],gW[Jj]),csub(C0[0],GC[Jj])]:
  for v in z:assert np.all(v[0]<=0) and np.all(v[1]>=0),('constant gauge response',Jj,np.max(v[0]),np.min(v[1]))
 print('PASS exact interval constant gauge response',Jj,flush=True)
# dual product contraction <F,m> plus coarse frame
def innerprod(a,c,b,d,order):
 return addin([csum(z,axis=(1,2)) for z in prodjet(conjjet(a),b,order)],prodjet(conjjet(c),d,order))
corr=I(np.zeros((Ntot,2)))
for j in [1,2]:
 z=innerprod(F,FC,mA[j-1],mC[j-1],3)
 corr=A(corr,cm(ci(I(1)),z[j])[0]) # c=-<F,m>, -i∂c = +i∂<F,m>
 for k in [1,2]:
  z=innerprod(Gf[j-1],Gc[j-1],mA[k-1],mC[k-1],6)
  idx=miidx[plus(e4(j),e4(k))]
  corr=S(corr,M(I(.25),z[idx][0])) # cjk=-<G,m>
cor=D(isum(corr,axis=0),I(Ntot));print('DIRECTED symmetric wrap correction source energies',cor)
print('DIRECTED symmetric exchange correction',D(N(S(get(cor,0),get(cor,1))),I(64)))

def ldl_solve(M0,B):
 # M0 is N x 4 x 4 real SPD interval, B N x 4 x 2 complex
 Dg=[];Lg={}
 for i in range(4):
   z=get(M0,(slice(None),i,i))
   for j in range(i):z=S(z,M(Dg[j],sq(Lg[i,j])))
   assert np.all(z[0]>0),('positive pivot',i,np.min(z[0]))
   Dg.append(z)
   for k in range(i+1,4):
    v=get(M0,(slice(None),k,i))
    for j in range(i):v=S(v,M(Dg[j],M(Lg[k,j],Lg[i,j])))
    Lg[k,i]=D(v,z)
 Y=[]
 for i in range(4):
  z=cf(B,(slice(None),i,slice(None)))
  for j in range(i):z=csub(z,cs(Y[j],tuple(t[:,None] for t in Lg[i,j])))
  Y.append(z)
 Z=[cs(Y[i],tuple(t[:,None] for t in D(I(1),Dg[i]))) for i in range(4)]
 X=[None]*4
 for i in reversed(range(4)):
  z=Z[i]
  for j in range(i+1,4):z=csub(z,cs(X[j],tuple(t[:,None] for t in Lg[j,i])))
  X[i]=z
 return cstack(X,1)

# Complete first-derivative gauge audit for the anchored affine forcing.
tmp=prodjet([cr(tuple(v[...,None] for v in z)) for z in qh[:3]],F,3)
gg=[csub(cm(ci(I(1)),csum(tmp[j],2)),z) for j,z in enumerate(prodjet([cr(tuple(v[...,None] for v in z)) for z in bp[:3]],[cshape(v,(Ntot,1,2)) for v in FC],3))]
for g in gg:
 for v in g:assert np.all(v[0]<=0) and np.all(v[1]>=0),('affine Ward derivative',np.max(v[0]),np.min(v[1]))
print('PASS complete affine Ward value and first derivatives')
# Same actual 4x4 anchored exchange, re-evaluated from symbolic D1 table as an independent force consistency check.
FF=F[0];FC0=FC[0];f0=f[0];q0=qh[0];ph0=phj[0]
den=isum(sq(q0),axis=2);pz=np.all(grid==0,axis=1);zero=pz[:,None]&np.all(aliases[None,:,:]==0,axis=2);safe=where(zero,I(1),den)
P=stack([stack([S(I(1 if i==j else 0),D(M(get(q0,(...,i)),get(q0,(...,j))),safe)) for j in range(4)],2) for i in range(4)],2)
a0=cs(csum(cs(cshape(FF,(Ntot,81,1,4,2)),tuple(v[...,None] for v in P)),3),tuple(v[:,:,None,None] for v in D(I(1),M(safe,I(L**4)))))
S0=stack([stack([D(isum(D(M(M(get(f0,(...,i)),get(f0,(...,j))),get(P,(slice(None),slice(None),i,j))),safe),axis=1),I(L**4)) for j in range(4)],1) for i in range(4)],1)
M0=A(S0,I(np.eye(4)))
qg=csum(cs(a0,tuple(v[...,None] for v in f0)),1)
Mg=ldl_solve(M0,qg);Mph=ldl_solve(M0,cshape((ph0,I(np.zeros((Ntot,4)))),(Ntot,4,1)))
rho=isum(M(ph0,get(Mph[0],(slice(None),slice(None),0))),axis=1);rho=where(pz,I(1),rho)
qMg=cm(ci(I(-1)),csum(cs(Mg,tuple(v[...,None] for v in ph0)),1))
X=cs(ca(qMg,FC0),tuple(v[:,None] for v in D(I(1),rho)));X=cwhere(pz[:,None],cr(I(0)),X)
Mq=cshape(cm(ci(I(1)),Mph),(Ntot,4,1));resw=csub(Mg,cm(Mq,cshape(X,(Ntot,1,2))))
v=cs(cshape(resw,(Ntot,1,4,2)),tuple(a[...,None] for a in f0))
aa=csub(a0,cs(csum(cs(cshape(v,(Ntot,81,1,4,2)),tuple(a[...,None] for a in P)),3),tuple(a[:,:,None,None] for a in D(I(1),M(safe,I(L**4))))))
aa=cwhere(pz[:,None,None,None],a0,aa);aa=cwhere(zero[:,:,None,None],cs(FF,D(I(1),I(L**2))),aa)
Et=ca(csum(cm(cj(FF),aa),axis=(1,2)),cm(cj(FC0),X))[0]
Ea=D(isum(Et,axis=0),I(Ntot));Esm=A(Ea,cor)
print('DIRECTED anchored exchange verification',D(N(S(get(Ea,0),get(Ea,1))),I(64)))
print('DIRECTED symmetric reconciled exchange',D(N(S(get(Esm,0),get(Esm,1))),I(64)))
