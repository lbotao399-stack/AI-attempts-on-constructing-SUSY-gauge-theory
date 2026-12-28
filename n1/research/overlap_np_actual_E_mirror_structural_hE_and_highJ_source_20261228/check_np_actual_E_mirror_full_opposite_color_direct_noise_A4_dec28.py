"""Directed actual first-Wilson-step full opposite-color centered direct noise A4, exact ordered separable symbolic frame moments, symmetric affine moment fixture."""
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
def jc(v):return (v,)+(I(0),)*5
def ja(a,b):return tuple(A(x,y) for x,y in zip(a,b))
def jn(a):return tuple(N(x) for x in a)
def js(a,b):return ja(a,jn(b))
def jm(a,b):
 v=[M(a[0],b[0]),A(M(a[1],b[0]),M(a[0],b[1])),A(M(a[2],b[0]),M(a[0],b[2]))]
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  v.append(A(A(M(a[l],b[0]),M(a[0],b[l])),A(M(a[j],b[k]),M(a[k],b[j]))))
 return tuple(v)
def jd(a,b):
 v=[D(a[0],b[0])]
 for j in [1,2]:v.append(D(S(a[j],M(v[0],b[j])),b[0]))
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  v.append(D(S(S(a[l],M(v[0],b[l])),A(M(v[j],b[k]),M(v[k],b[j]))),b[0]))
 return tuple(v)
def jpow(a,k):
 z=jc(I(1))
 for _ in range(k):z=jm(z,a)
 return z
def jget(a,i):return tuple(get(z,i) for z in a)
def jstack(a,axis):return tuple(stack([z[j] for z in a],axis) for j in range(6))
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
 Np=powers[0][0][0].shape[0];c=[[cr(I(np.zeros((Np,2)))) for i in range(4)] for r in range(6)]
 for (i,r),v in row.items():
  z=phase(powers,[-x for x in r])
  z=cs(cshape(z,(Np,1)),I(v))
  c[0][i]=ca(c[0][i],z)
  for j in [1,2]:c[j][i]=ca(c[j][i],cm(z,ci(I(-r[j]/2))))
  for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:c[l][i]=ca(c[l][i],cs(z,I(-r[j]*r[k]/4)))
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
 phj=(ph,M(cp,I(np.eye(4)[1])),M(cp,I(np.eye(4)[2])),M(M(sp,I(-.5)),I(np.eye(4)[1])),I(np.zeros_like(sp[0])),M(M(sp,I(-.5)),I(np.eye(4)[2])))
 qhj=(qh,M(D(ck,I(L)),I(np.eye(4)[1])),M(D(ck,I(L)),I(np.eye(4)[2])),M(D(sk,I(-2*L**2)),I(np.eye(4)[1])),I(np.zeros_like(sk[0])),M(D(sk,I(-2*L**2)),I(np.eye(4)[2])))
 phj=tuple((v[0][:,None,:],v[1][:,None,:]) for v in phj)
 ratio=jd(phj,jwhere(zker,jc(I(1)),qhj));ratio=jwhere(zker,(I(L),I(0),I(0),M(D(I(1-L**2),I(12*L)),I(np.eye(4)[1])),I(0),M(D(I(1-L**2),I(12*L)),I(np.eye(4)[2]))),ratio)
 cosk=trig(k,True);sink=trig(k,False)
 box=(D(A(I(1),M(I(2),cosk)),I(3)),M(D(M(I(-2),sink),I(3*L)),I(np.eye(4)[1])),M(D(M(I(-2),sink),I(3*L)),I(np.eye(4)[2])),M(D(M(I(-2),cosk),I(3*L**2)),I(np.eye(4)[1])),I(np.zeros_like(cosk[0])),M(D(M(I(-2),cosk),I(3*L**2)),I(np.eye(4)[2])))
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
 K2=[]
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  z=np.zeros((Np,4,4));m=I(np.zeros((Np,81,4,4)))
  for i in range(4):
   for r in range(4):
    val=2*int(i==r)*int(j==k)-int(i==j)*int(r==k)-int(i==k)*int(r==j)
    z[:,i,r]=val
    af=D(S(M(c0,I(int(i==r)*(2*J*int(j==k)+2*int(i==j)*int(i==k)))),I(val)),I(L))
    m[0][:,40,i,r]=af[0];m[1][:,40,i,r]=af[1]
  K2.append(I(z));mat[l]=where(pz[:,None,None,None],m,mat[l])
 mat=tuple(mat)
 K=tuple(where(pz[:,None,None],I(0) if j<3 else K2[j-3],z) for j,z in enumerate(K))
 # Verify full actual stationary column identity and both differentiated identities.
 for i in range(4):
  for j in range(4):
   qa=jsum(jm(jget(f,(slice(None),slice(None),i)),jget(mat,(slice(None),slice(None),i,j))),1)
   rhs=js(jc(I(1 if i==j else 0)),jget(K,(slice(None),i,j)))
   for diff in js(qa,rhs):assert np.all(diff[0]<=0) and np.all(diff[1]>=0),('Q1 A0 identity',i,j)

 pw=powers((cp,sp),4);kw=powers((ck,sk),56)
 c=source(pw)
 U=[complex_apply(mat[0],c[0])]
 R=[complex_apply(K[0],c[0])]
 for j in [1,2]:
  U.append(ca(complex_apply(mat[j],c[0]),complex_apply(mat[0],c[j])))
  R.append(ca(complex_apply(K[j],c[0]),complex_apply(K[0],c[j])))
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  U.append(ca(ca(complex_apply(mat[l],c[0]),complex_apply(mat[0],c[l])),ca(complex_apply(mat[j],c[k]),complex_apply(mat[k],c[j]))))
  R.append(ca(ca(complex_apply(K[l],c[0]),complex_apply(K[0],c[l])),ca(complex_apply(K[j],c[k]),complex_apply(K[k],c[j]))))
 phasep=cshape((cp,sp),(Np,4,1));pj=[phasep]
 for j in [1,2]:pj.append(cm(phasep,ci(I(np.eye(4)[j][None,:,None]/2))))
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:pj.append(cs(phasep,I(-np.eye(4)[j][None,:,None]*np.eye(4)[k][None,:,None]/4)))
 R=jcm(pj,R);cb=jcm(pj,c)
 return U,R,cb

def jcm(a,b):
 v=[cm(a[0],b[0]),ca(cm(a[1],b[0]),cm(a[0],b[1])),ca(cm(a[2],b[0]),cm(a[0],b[2]))]
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  v.append(ca(ca(cm(a[l],b[0]),cm(a[0],b[l])),ca(cm(a[j],b[k]),cm(a[k],b[j]))))
 return v
def jca(a,b):return [ca(x,y) for x,y in zip(a,b)]
def jcs(a,b):return [cs(x,b) for x in a]
def jcz(shape):return [(I(np.zeros(shape)),I(np.zeros(shape))) for _ in range(6)]
def Fri(x):
 v=float(x);q=Fr.from_float(v)
 return I(v) if q==x else ((np.asarray(np.nextafter(v,-np.inf)),np.asarray(v)) if q>x else (np.asarray(v),np.asarray(np.nextafter(v,np.inf))))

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
import math
if True:
 Ops={}
 for i,t in it.product(range(4),repeat=2):
  Ops[i,t]=basis(i,t)
 print('symbol terms D1,D2',sum(len(ex) for b in Ops.values() for ex in b[0].values()),sum(len(ex) for b in Ops.values() for ex in b[1].values()))
 print('factor tables cache',Cuni.cache_info(),Huni.cache_info())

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
if True:
 E={k:tuple({y:compress(ex) for y,ex in z.items()} for z in b) for k,b in Ops.items()}
 print('compressed terms D1,D2',sum(len(ex) for b in E.values() for ex in b[0].values()),sum(len(ex) for b in E.values() for ex in b[1].values()))
 print('unique factors',len(set(f for b in E.values() for z in b for ex in z.values() for k in ex for f in k)))

# Directed Laurent factor tables and two momentum derivative jets
nf=n*L;fi=np.arange(-nf//2,nf//2);kk=M(PI,D(I(2*fi),I(nf)))
base=(trig(D(kk,I(2)),True),trig(D(kk,I(2)),False))
allf=set(f for b in E.values() for z in b for ex in z.values() for key in ex for f in key)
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
 z=jcz((nf,nf,nf,nf))
 for (f0,f3),lst in groups.items():
  v=jcz((nf,nf))
  for f1,f2,c in lst:v=jca(v,jcs(inner(f1,f2),Fri(c)))
  v=[cm(outer(f0,f3),cshape(x,(1,nf,nf,1))) for x in v]
  z=jca(z,v)
 return z
# true first-step source responses, complete fine Fourier aliases
grid=np.array(list(itertools.product(np.arange(-n//2,n//2),repeat=4)));Ntot=len(grid)
findex=grid[:,None,:]+n*aliases[None,:,:]+nf//2
find=tuple(findex[:,:,i] for i in range(4))
batch=int(sys.argv[2]) if len(sys.argv)>2 else 64
allU=[];allR=[];allc=[]
for st in range(0,Ntot,batch):
 U,R,cb=response(grid[st:st+batch]);allU.append(U);allR.append(R);allc.append(cb)
def concat(jets):
 return [tuple(tuple(np.concatenate([j[d][c][e] for j in jets],axis=0) for e in range(2)) for c in range(2)) for d in range(6)]
U=concat(allU);R=concat(allR);cb=concat(allc)
# evaluate actual polynomial source response output for first and second opposite-color predictor jets
out=[{},{}]
for (i,t),b in E.items():
 data=[cf(z,(slice(None),slice(None),t,slice(None))) for z in U]
 for level,op in enumerate(b):
  for y,ex in op.items():
   if not ex:continue
   v=eval_symbol(ex)
   sv=[cshape(cf(z,find),(Ntot,81,1)) for z in v]
   r=[csum(z,1) for z in jcm(sv,data)]
   key=(i,y)
   if key not in out[level]:out[level][key]=jcz((Ntot,2))
   out[level][key]=jca(out[level][key],r)
 print('complete symbol',i,t,flush=True)
# exact root axis cross-check against prior single-wave opposite-color centered noise result.
mask=np.all(grid==np.array([0,n//4,0,0]),axis=1) if n%4==0 else np.zeros(Ntot,dtype=bool)
def energy_root():
 result=I(np.zeros((Ntot,2)))
 for i in range(4):
  J1=out[0].get((i,(0,0)),jcz((Ntot,2)))[0]
  J2=out[1].get((i,(0,0)),jcz((Ntot,2)))[0]
  r=cf(R[0],(slice(None),i,slice(None)))
  result=A(result,S(A(sq(J1[0]),sq(J1[1])),M(I(2),cm(r,cj(J2))[0])))
 return result
if np.any(mask):
 rt=energy_root()
 d=D(S(get(rt,(slice(None),0)),get(rt,(slice(None),1))),I(64))
 assert np.all(d[0][mask]<.0062105689) and np.all(d[1][mask]>.0062105688),d
 print('PASS root opposite-color prior E-mode interval',d[0][mask],d[1][mask],flush=True)
# symmetrically centered true-cover affine moments of real source products
def mprod(a,b,y):
 if sum(y)==0:return cm(a[0],cj(b[0]))[0]
 if sum(y)==1:
  l=1 if y[0] else 2
  return M(I(.5),ca(cm(cm(ci(I(1)),a[l]),cj(b[0])),cm(a[0],cj(cm(ci(I(1)),b[l]))))[0])
 if y==(2,0):j,k,l=1,1,3
 elif y==(1,1):j,k,l=1,2,4
 elif y==(0,2):j,k,l=2,2,5
 else:raise ValueError(y)
 s=ca(ca(cm(cn(a[l]),cj(b[0])),cm(a[0],cj(cn(b[l])))),ca(cm(a[j],cj(b[k])),cm(a[k],cj(b[j]))))
 return M(I(.25),s[0])
V=I(np.zeros((Ntot,2)))
for i in range(4):
 items=[(y,z) for (j,y),z in out[0].items() if i==j]
 for y,z in items:
  for b,w in items:V=A(V,mprod(z,w,plus(y,b)))
 rr=[cf(z,(slice(None),i,slice(None))) for z in R]
 for (j,y),z in out[1].items():
  if i==j:V=S(V,M(I(2),mprod(rr,z,y)))
 if i in [0,3]:
  h=[cf(z,(slice(None),i,slice(None))) for z in cb]
  V=S(V,D(mprod(rr,h,(2,0) if i==0 else (0,2)),I(3)))
tot=D(isum(S(get(V,(slice(None),0)),get(V,(slice(None),1)))),I(64*Ntot))
print('DIRECTED full centered direct opposite-color noise quartic',tot)
