
import numpy as np, math,itertools as it
from fractions import Fraction
PI=(np.nextafter(np.pi,-np.inf),np.nextafter(np.pi,np.inf))
def lo(x):return np.nextafter(x,-np.inf)
def hi(x):return np.nextafter(x,np.inf)
def ia(a,b):return lo(a[0]+b[0]),hi(a[1]+b[1])
def ing(a):return -a[1],-a[0]
def im(a,b):
 v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
 return lo(np.minimum.reduce(v)),hi(np.maximum.reduce(v))
def isq(a):
 mn=np.minimum(a[0]*a[0],a[1]*a[1]);mn=np.where((a[0]<=0)&(a[1]>=0),0,mn);mx=np.maximum(a[0]*a[0],a[1]*a[1]);return lo(mn),hi(mx)
def ii0(a):
 assert np.all(a[0]>0) or np.all(a[1]<0),('inv',np.min(a[0]),np.max(a[1]))
 return lo(1/a[1]),hi(1/a[0])
def idiv(a,b):return im(a,ii0(b))
def isqrt(a):
 assert np.all(a[0]>=0)
 return lo(np.sqrt(a[0])),hi(np.sqrt(a[1]))
def ci(v):
 x=float(v);return lo(x),hi(x)
IZ=(0.,0.);IO=(1.,1.)
def powi(a,n):
 if n<0:return powi(ii0(a),-n)
 r=IO
 while n:
  if n&1:r=im(r,a)
  n//=2
  if n:a=isq(a)
 return r
# Point sin,cos rigorous Taylor on [0,pi/2+small].
def trighalf(x):
 xx=(lo(x),hi(x));t=isq(xx);one=IO;ss=xx;cc=one;a=xx;b=one
 for j in range(1,18):
  a=ing(idiv(im(a,t),(float(2*j*(2*j+1)),float(2*j*(2*j+1)))))
  b=ing(idiv(im(b,t),(float((2*j-1)*(2*j)),float((2*j-1)*(2*j)))))
  ss=ia(ss,a);cc=ia(cc,b)
 # remainder ≤(pi/2+ulp)^36/36! <1e-31
 return ia(ss,(-1e-29,1e-29)),ia(cc,(-1e-29,1e-29))
def xinputs(kl,kh):
 sl,cl=trighalf(kl/2);su,cu=trighalf(kh/2)
 sh=(np.maximum(0,sl[0]),np.where(kh>=PI[0],1.,np.minimum(1,su[1])));ch=(np.maximum(0,cu[0]),np.minimum(1,cl[1]))
 x=im((4.,4.),isq(sh));x=(np.maximum(0,x[0]),np.minimum(4,x[1]))
 sn=im((2.,2.),im(sh,ch));sn=(np.maximum(0,sn[0]),np.minimum(1,sn[1]))
 co=ia(IO,ing(im((.5,.5),x)))
 return x,sn,co
# interval Taylor jets through arbitrary selected order J (global bounded fixed 4)
J=4
def jc(v):return [v]+[IZ]*J
def ja(a,b):return [ia(x,y)for x,y in zip(a,b)]
def jneg(a):return [ing(x)for x in a]
def jm(a,b):
 out=[]
 for n in range(J+1):
  q=IZ
  for i in range(n+1):
   if a[i] is IZ or b[n-i] is IZ:continue
   q=ia(q,im(a[i],b[n-i]))
  out.append(q)
 return out
def jscale(a,c):return [im(x,c)if x is not IZ else IZ for x in a]
def jinv(a):
 b=[ii0(a[0])]
 for n in range(1,J+1):
  t=IZ
  for i in range(1,n+1):
   if a[i] is IZ or b[n-i] is IZ:continue
   t=ia(t,im(a[i],b[n-i]))
  b.append(ing(im(b[0],t)))
 return b
def jsqrt(a):
 b=[isqrt(a[0])];den=im((2.,2.),b[0])
 for n in range(1,J+1):
  t=IZ
  for i in range(1,n):
   t=ia(t,im(b[i],b[n-i]))
  b.append(idiv(ia(a[n],ing(t)),den))
 return b
def jpow(a,n):
 if n<0:return jpow(jinv(a),-n)
 r=jc(IO);x=a
 while n:
  if n&1:r=jm(r,x)
  n//=2
  if n:x=jm(x,x)
 return r
def jsum(xs):
 r=jc(IZ)
 for x in xs:r=ja(r,x)
 return r
def jprod(xs):
 r=jc(IO)
 for x in xs:r=jm(r,x)
 return r
def variables(kl,kh,axis=None,globalang=False):
 X,S,C=xinputs(kl,kh);xs=[]
 for i in range(4):
  xx=(X[0][:,i],X[1][:,i]);ss=(S[0][:,i],S[1][:,i]);cc=(C[0][:,i],C[1][:,i])
  z=jc(xx)
  if axis==i and J>=1:
   z[1]=im((2.,2.),ss)
   if J>=2:z[2]=cc
   if J>=3:z[3]=im(ci(-1/3),ss)
   if J>=4:z[4]=im(ci(-1/12),cc)
  xs.append(z)
 A=jsum(xs);A[0]=(np.maximum(0,A[0][0]),np.minimum(16,A[0][1]))
 if globalang:
  b=jc((0.,3/8));c=jc((0.,1/16));d=jc((0.,1/256))
 else:
  invA=jinv(A);b=jm(jsum([jprod([xs[i]for i in s])for s in it.combinations(range(4),2)]),jpow(invA,2))
  c=jm(jsum([jprod([xs[i]for i in s])for s in it.combinations(range(4),3)]),jpow(invA,3))
  d=jm(jprod(xs),jpow(invA,4))
  for v,m in [(b,3/8),(c,1/16),(d,1/256)]:v[0]=(np.maximum(0,v[0][0]),np.minimum(m,v[0][1]))
 W=jsqrt(ja(jc(IO),jscale(jm(jpow(A,2),b),(.5,.5))));T=ja(W,jc(IO));Q=ja(jc((.5,.5)),jscale(jm(jm(A,b),jinv(T)),(.5,.5)))
 return [A,b,c,d,W,T,Q]
def term_eval(v,terms):
 # terms = list (rational coeff, exponents in A,b,c,d,W,T,Q)
 caches=[]
 for i,u in enumerate(v):
  exps={e[i]for c,e in terms};caches.append({n:jpow(u,n)for n in exps})
 out=jc(IZ)
 for c,e in terms:
  xx=jprod([caches[i][n]for i,n in enumerate(e)if n])
  out=ja(out,jscale(xx,ci(c)))
 return out

def horner_j(poly,vs):
 if len(vs)==0:
  co=sum(poly.values(),Fraction(0));return jc(ci(co))
 groups={}
 for ex,co in poly.items():groups.setdefault(ex[0],{})[ex[1:]]=co
 m=max(groups);r=horner_j(groups[m],vs[1:])
 for n in range(m-1,-1,-1):
  r=jm(r,vs[0])
  if n in groups:r=ja(r,horner_j(groups[n],vs[1:]))
 return r
def prepare(terms):
 # common W,T,Q denominator, transform b/T for each monomial
 w0,t0,q0=terms[0][1][4],terms[0][1][5]+terms[0][1][1],terms[0][1][6]
 poly={}
 for co,e in terms:
  assert (e[4],e[5]+e[1],e[6])==(w0,t0,q0)
  r=min(e[0],e[1]);key=(e[0]-r,r,e[1]-r,e[2],e[3]);poly[key]=poly.get(key,Fraction(0))+co
 return poly,(w0,t0,q0)
def fun(v,prep):
 pp,pow=prep;A,b,c,d,W,T,Q=v
 bp=jm(b,jinv(T));vv=jm(A,bp);vv[0]=(np.maximum(0,vv[0][0]),np.minimum(hi(np.sqrt(.75)),vv[0][1]));num=horner_j(pp,[A,vv,bp,c,d])
 return jm(num,jprod([jpow(x,n)for x,n in zip([W,T,Q],pow)]))
def actualbox(kl,kh,prep,need_global=False,axis=None):
 return fun(variables(kl,kh,axis=axis,globalang=need_global),prep)
def gnodes(ii,N):
 root=isqrt((3.,3.));d=ii0(im((2.,2.),root));gp=ia((.5,.5),d);gm=ia((.5,.5),ing(d))
 for ss in it.product(range(2),repeat=4):
  l=[];u=[]
  for j,s in enumerate(ss):
   g=gp if s else gm;xx=im(PI,idiv(ia((ii[:,j].astype(float),ii[:,j].astype(float)),g),(float(N),float(N))))
   l.append(xx[0]);u.append(xx[1])
  yield np.stack(l,axis=1),np.stack(u,axis=1)
def integrate(N,prep,batch=2048,near=.15):
 global J
 indices=list(it.combinations_with_replacement(range(N),4));Lsum=[];Usum=[];Qsum=[];Esum=[]
 h=hi(PI[1]/(2*N));errcoef=hi(hi(hi(h*h)*hi(h*h))*hi(4/45))
 for start in range(0,len(indices),batch):
  idx=np.array(indices[start:start+batch]);weights=np.array([math.factorial(4)//math.prod(math.factorial(n.count(x))for x in set(n)) for n in indices[start:start+batch]],float)
  kl=np.maximum(0,lo(PI[0]*lo(idx.astype(float)/N)));kh=hi(PI[1]*hi((idx+1).astype(float)/N))
  X,S,C=xinputs(kl,kh);Amin=X[0].sum(1)
  # direct interval bound, angular global only on A=0 cell
  J=0
  gl=Amin<=1e-14;cl=np.empty(len(idx));cu=cl.copy()
  if gl.any():cl[gl],cu[gl]=actualbox(kl[gl],kh[gl],prep,True)[0]
  if (~gl).any():cl[~gl],cu[~gl]=actualbox(kl[~gl],kh[~gl],prep)[0]
  # Gauss quadrature with outward node intervals. Compute all nodes, then integrate mean.
  q=IZ
  for l,u in gnodes(idx,N):
   v=actualbox(l,u,prep)[0];q=ia(q,im((1/16,1/16),v))
  # derivative bounds away from origin; near cells use direct range.
  err=np.full(len(idx),np.inf);use=Amin>=near
  if use.any():
   J=4;dsum=np.zeros(use.sum())
   for ax in range(4):
    jet=actualbox(kl[use],kh[use],prep,axis=ax)
    dsum=hi(dsum+np.maximum(abs(jet[4][0]),abs(jet[4][1])))
   err[use]=hi(errcoef*dsum)
  low=np.maximum(cl,lo(q[0]-err));high=np.minimum(cu,hi(q[1]+err))
  assert np.all(low<=high)
  # positive exact orbit weight divided N^4; interval multiplication for arbitrary sign.
  frac=(lo(weights/N**4),hi(weights/N**4));ll,uu=im((low,high),frac)
  Lsum.extend(ll.tolist());Usum.extend(uu.tolist());Qsum.extend((weights*(q[0]+q[1])/2/N**4).tolist());Esum.extend((weights*(high-low)/N**4).tolist())
  print('BOX',N,start,'/',len(indices),'range width',math.fsum(Esum),flush=True)
 # math.fsum of finite outward endpoints, pad by 1e-12 absolute conservative
 sl=0.;su=0.
 for x in Lsum:sl=lo(sl+x)
 for x in Usum:su=hi(su+x)
 return sl,su,math.fsum(Qsum)


raw=[[0,0,0,0,-3,-3,-2,"-1/2"],[0,1,0,0,-3,-4,-2,"2/9"],[1,0,0,0,-3,-3,-2,"1/24"],[1,0,1,0,-3,-3,-2,"7/12"],[1,1,0,0,-3,-4,-2,"-8/3"],[1,2,0,0,-3,-5,-2,"-14/9"],[2,0,0,1,-3,-3,-2,"11/72"],[2,0,1,0,-3,-3,-2,"-1/9"],[2,1,0,0,-3,-4,-2,"-151/288"],[2,1,1,0,-3,-4,-2,"1/12"],[2,2,0,0,-3,-5,-2,"-113/36"],[3,0,0,1,-3,-3,-2,"1/72"],[3,0,1,0,-3,-3,-2,"7/2304"],[3,0,2,0,-3,-3,-2,"-1/32"],[3,1,0,0,-3,-4,-2,"35/576"],[3,1,0,1,-3,-4,-2,"5/24"],[3,1,1,0,-3,-4,-2,"337/576"],[3,2,0,0,-3,-5,-2,"-479/144"],[3,3,0,0,-3,-6,-2,"-137/36"],[4,0,0,1,-3,-3,-2,"-1/2304"],[4,0,1,0,-3,-3,-2,"-1/1152"],[4,0,1,1,-3,-3,-2,"1/96"],[4,0,2,0,-3,-3,-2,"-1/1536"],[4,1,0,1,-3,-4,-2,"11/48"],[4,1,1,0,-3,-4,-2,"-85/1152"],[4,2,0,0,-3,-5,-2,"-109/576"],[4,2,1,0,-3,-5,-2,"49/576"],[4,3,0,0,-3,-6,-2,"-1249/288"],[5,0,0,1,-3,-3,-2,"1/3072"],[5,0,1,1,-3,-3,-2,"1/384"],[5,0,2,0,-3,-3,-2,"-1/6144"],[5,1,0,1,-3,-4,-2,"11/2304"],[5,1,1,0,-3,-4,-2,"-5/768"],[5,1,2,0,-3,-4,-2,"-7/256"],[5,2,0,0,-3,-5,-2,"23/768"],[5,2,0,1,-3,-5,-2,"5/18"],[5,2,1,0,-3,-5,-2,"181/768"],[5,3,0,0,-3,-6,-2,"-53/32"],[5,4,0,0,-3,-7,-2,"-491/144"],[6,1,0,1,-3,-4,-2,"1/9216"],[6,1,1,0,-3,-4,-2,"-7/9216"],[6,1,1,1,-3,-4,-2,"1/96"],[6,1,2,0,-3,-4,-2,"-5/3072"],[6,2,0,1,-3,-5,-2,"41/384"],[6,2,1,0,-3,-5,-2,"-1/36"],[6,3,0,0,-3,-6,-2,"-83/4608"],[6,3,1,0,-3,-6,-2,"5/128"],[6,4,0,0,-3,-7,-2,"-2663/1152"],[7,1,0,1,-3,-4,-2,"1/6144"],[7,1,1,1,-3,-4,-2,"1/768"],[7,1,2,0,-3,-4,-2,"-1/12288"],[7,2,0,1,-3,-5,-2,"-1/384"],[7,2,1,0,-3,-5,-2,"-13/4096"],[7,2,2,0,-3,-5,-2,"-1/128"],[7,3,0,0,-3,-6,-2,"5/1152"],[7,3,0,1,-3,-6,-2,"145/1152"],[7,3,1,0,-3,-6,-2,"401/9216"],[7,4,0,0,-3,-7,-2,"-613/1536"],[7,5,0,0,-3,-8,-2,"-883/576"],[8,2,0,1,-3,-5,-2,"1/6144"],[8,2,1,0,-3,-5,-2,"-1/6144"],[8,2,1,1,-3,-5,-2,"1/384"],[8,2,2,0,-3,-5,-2,"-1/6144"],[8,3,0,1,-3,-6,-2,"71/4608"],[8,3,1,0,-3,-6,-2,"-91/18432"],[8,4,0,0,-3,-7,-2,"-1/512"],[8,4,1,0,-3,-7,-2,"85/9216"],[8,5,0,0,-3,-8,-2,"-2777/4608"],[9,3,0,1,-3,-6,-2,"-7/9216"],[9,3,1,0,-3,-6,-2,"-41/73728"],[9,3,2,0,-3,-6,-2,"-1/2048"],[9,4,0,1,-3,-7,-2,"25/1152"],[9,4,1,0,-3,-7,-2,"47/12288"],[9,5,0,0,-3,-8,-2,"-455/9216"],[9,6,0,0,-3,-9,-2,"-863/2304"],[10,4,0,1,-3,-7,-2,"1/9216"],[10,4,1,0,-3,-7,-2,"-7/12288"],[10,5,0,0,-3,-8,-2,"-13/18432"],[10,5,1,0,-3,-8,-2,"1/1024"],[10,6,0,0,-3,-9,-2,"-473/6144"],[11,5,0,1,-3,-8,-2,"5/4608"],[11,5,1,0,-3,-8,-2,"1/24576"],[11,6,0,0,-3,-9,-2,"-191/73728"],[11,7,0,0,-3,-10,-2,"-55/1152"],[12,6,0,0,-3,-9,-2,"1/73728"],[12,6,1,0,-3,-9,-2,"1/36864"],[12,7,0,0,-3,-10,-2,"-131/36864"],[13,7,0,0,-3,-10,-2,"11/147456"],[13,8,0,0,-3,-11,-2,"-23/9216"],[14,8,0,0,-3,-11,-2,"1/12288"]]
d={}
for t in raw:
 ex=tuple(t[:-1]);d[ex]=d.get(ex,Fraction(0))+Fraction(t[-1])
terms=[(c,e)for e,c in d.items()if c]
prep=prepare(terms)
import sys
N=int(sys.argv[1])if len(sys.argv)>1 else 32
Rl,Ru,Q0=integrate(N,prep,batch=2048,near=.1)
Z0=(lo(.1549329853774398),hi(.15493438149590594))
S=im(ci(Fraction(2,3)),Z0)
R=ia((Rl,Ru),S)
print('residual',Rl,Ru,'Gauss',Q0,'singular',S,'FINAL',R,flush=True)

assert R[0]>0
