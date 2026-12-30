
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


raw=[[0,0,0,0,-1,-3,-3,"25/48"],[0,0,1,0,-1,-3,-3,"1/2"],[0,1,0,0,-1,-4,-3,"31/18"],[0,2,0,0,-1,-5,-3,"-4/9"],[1,0,0,1,-1,-3,-3,"7/36"],[1,0,1,0,-1,-3,-3,"67/288"],[1,1,0,0,-1,-4,-3,"197/72"],[1,2,0,0,-1,-5,-3,"47/18"],[2,0,0,1,-1,-3,-3,"5/64"],[2,0,1,0,-1,-3,-3,"-5/128"],[2,0,2,0,-1,-3,-3,"-3/64"],[2,1,0,0,-1,-4,-3,"197/576"],[2,1,0,1,-1,-4,-3,"7/36"],[2,1,1,0,-1,-4,-3,"187/288"],[2,2,0,0,-1,-5,-3,"785/144"],[2,3,0,0,-1,-6,-3,"1/9"],[3,0,0,1,-1,-3,-3,"23/1152"],[3,0,1,0,-1,-3,-3,"5/576"],[3,0,2,0,-1,-3,-3,"-3/256"],[3,1,0,1,-1,-4,-3,"133/576"],[3,1,1,0,-1,-4,-3,"1/24"],[3,2,0,0,-1,-5,-3,"967/576"],[3,2,1,0,-1,-5,-3,"1/16"],[3,3,0,0,-1,-6,-3,"245/48"],[4,0,2,0,-1,-3,-3,"-1/1024"],[4,1,0,1,-1,-4,-3,"47/768"],[4,1,1,0,-1,-4,-3,"3/128"],[4,1,2,0,-1,-4,-3,"-7/256"],[4,2,0,0,-1,-5,-3,"31/576"],[4,2,0,1,-1,-5,-3,"11/72"],[4,2,1,0,-1,-5,-3,"67/384"],[4,3,0,0,-1,-6,-3,"1879/576"],[4,4,0,0,-1,-7,-3,"89/72"],[5,1,0,1,-1,-4,-3,"5/4608"],[5,1,1,0,-1,-4,-3,"1/4608"],[5,1,2,0,-1,-4,-3,"-1/512"],[5,2,0,1,-1,-5,-3,"163/2304"],[5,2,1,0,-1,-5,-3,"185/4608"],[5,3,0,0,-1,-6,-3,"59/192"],[5,3,1,0,-1,-6,-3,"1/192"],[5,4,0,0,-1,-7,-3,"1625/576"],[6,2,0,1,-1,-5,-3,"1/384"],[6,2,1,0,-1,-5,-3,"1/2048"],[6,2,2,0,-1,-5,-3,"-1/512"],[6,3,0,0,-1,-6,-3,"-5/4608"],[6,3,0,1,-1,-6,-3,"17/576"],[6,3,1,0,-1,-6,-3,"49/1536"],[6,4,0,0,-1,-7,-3,"1507/2304"],[6,5,0,0,-1,-8,-3,"217/288"],[7,3,0,1,-1,-6,-3,"11/4608"],[7,3,1,0,-1,-6,-3,"1/768"],[7,4,0,0,-1,-7,-3,"73/9216"],[7,4,1,0,-1,-7,-3,"-1/384"],[7,5,0,0,-1,-8,-3,"443/768"],[8,4,0,0,-1,-7,-3,"-1/3072"],[8,4,0,1,-1,-7,-3,"1/1152"],[8,4,1,0,-1,-7,-3,"25/18432"],[8,5,0,0,-1,-8,-3,"13/384"],[8,6,0,0,-1,-9,-3,"61/384"],[9,5,0,0,-1,-8,-3,"-19/18432"],[9,6,0,0,-1,-9,-3,"337/9216"],[10,6,0,0,-1,-9,-3,"-13/12288"],[10,7,0,0,-1,-10,-3,"49/4608"],[11,7,0,0,-1,-10,-3,"-1/2304"],[12,8,0,0,-1,-11,-3,"-1/9216"],[0,0,1,0,0,-2,-3,"-1/6"],[0,1,0,0,0,-3,-3,"7/72"],[0,2,0,0,0,-4,-3,"-1/9"],[1,0,0,1,0,-2,-3,"-1/48"],[1,0,1,0,0,-2,-3,"3/64"],[1,1,0,0,0,-3,-3,"17/288"],[1,2,0,0,0,-4,-3,"-3/8"],[2,0,0,1,0,-2,-3,"1/288"],[2,0,1,0,0,-2,-3,"1/2304"],[2,0,2,0,0,-2,-3,"1/64"],[2,1,0,0,0,-3,-3,"-1/96"],[2,1,0,1,0,-3,-3,"-1/48"],[2,1,1,0,0,-3,-3,"-1/192"],[2,2,0,0,0,-4,-3,"17/144"],[2,3,0,0,0,-5,-3,"-5/36"],[3,1,0,1,0,-3,-3,"-1/576"],[3,1,1,0,0,-3,-3,"-1/288"],[3,2,0,0,0,-4,-3,"-5/1152"],[3,2,1,0,0,-4,-3,"1/96"],[3,3,0,0,0,-5,-3,"-7/96"],[4,2,0,1,0,-4,-3,"-1/192"],[4,2,1,0,0,-4,-3,"-5/768"],[4,3,0,0,0,-5,-3,"1/72"],[4,4,0,0,0,-6,-3,"-1/24"],[5,3,0,0,0,-5,-3,"1/2304"],[5,3,1,0,0,-5,-3,"1/384"],[5,4,0,0,0,-6,-3,"-5/1152"],[6,4,0,0,0,-6,-3,"1/4608"],[6,5,0,0,0,-7,-3,"-1/576"],[7,5,0,0,0,-7,-3,"-1/4608"],[8,6,0,0,0,-8,-3,"1/2304"],[0,0,0,0,-1,-3,-3,"1/24"],[0,0,1,0,-1,-3,-3,"1/2"],[0,1,0,0,-1,-4,-3,"-5/36"],[0,2,0,0,-1,-5,-3,"-32/9"],[1,0,0,1,-1,-3,-3,"1/72"],[1,0,1,0,-1,-3,-3,"1/144"],[1,1,0,0,-1,-4,-3,"-1/36"],[1,2,0,0,-1,-5,-3,"-17/36"],[1,3,0,0,-1,-6,-3,"-10/3"],[2,0,0,1,-1,-3,-3,"5/576"],[2,0,1,0,-1,-3,-3,"-19/1152"],[2,0,2,0,-1,-3,-3,"-3/64"],[2,1,0,0,-1,-4,-3,"5/288"],[2,1,0,1,-1,-4,-3,"1/72"],[2,1,1,0,-1,-4,-3,"107/288"],[2,2,0,0,-1,-5,-3,"-5/48"],[2,3,0,0,-1,-6,-3,"-46/9"],[2,4,0,0,-1,-7,-3,"-10/9"],[3,0,0,1,-1,-3,-3,"-7/2304"],[3,0,1,0,-1,-3,-3,"-1/1152"],[3,0,2,0,-1,-3,-3,"-3/256"],[3,1,0,1,-1,-4,-3,"13/576"],[3,1,1,0,-1,-4,-3,"1/128"],[3,2,0,0,-1,-5,-3,"-13/288"],[3,2,1,0,-1,-5,-3,"1/96"],[3,3,0,0,-1,-6,-3,"-25/72"],[3,4,0,0,-1,-7,-3,"-5"],[4,0,2,0,-1,-3,-3,"-1/1024"],[4,1,1,0,-1,-4,-3,"1/256"],[4,1,2,0,-1,-4,-3,"-7/256"],[4,2,0,0,-1,-5,-3,"-1/144"],[4,2,0,1,-1,-5,-3,"1/72"],[4,2,1,0,-1,-5,-3,"17/144"],[4,3,0,0,-1,-6,-3,"-1/18"],[4,4,0,0,-1,-7,-3,"-26/9"],[4,5,0,0,-1,-8,-3,"-5/3"],[5,1,0,1,-1,-4,-3,"5/9216"],[5,1,1,0,-1,-4,-3,"1/2304"],[5,1,2,0,-1,-4,-3,"-1/512"],[5,2,0,1,-1,-5,-3,"17/2304"],[5,2,1,0,-1,-5,-3,"17/768"],[5,3,0,0,-1,-6,-3,"-85/2304"],[5,3,1,0,-1,-6,-3,"1/192"],[5,4,0,0,-1,-7,-3,"-11/96"],[5,5,0,0,-1,-8,-3,"-35/12"],[6,2,0,1,-1,-5,-3,"19/9216"],[6,2,1,0,-1,-5,-3,"25/18432"],[6,2,2,0,-1,-5,-3,"-1/512"],[6,3,0,0,-1,-6,-3,"-5/2304"],[6,3,0,1,-1,-6,-3,"5/1152"],[6,3,1,0,-1,-6,-3,"119/4608"],[6,4,0,0,-1,-7,-3,"-71/2304"],[6,5,0,0,-1,-8,-3,"-59/72"],[6,6,0,0,-1,-9,-3,"-35/36"],[7,3,0,1,-1,-6,-3,"1/512"],[7,3,1,0,-1,-6,-3,"35/18432"],[7,4,0,0,-1,-7,-3,"-5/768"],[7,4,1,0,-1,-7,-3,"-1/1536"],[7,5,0,0,-1,-8,-3,"-3/128"],[7,6,0,0,-1,-9,-3,"-5/6"],[8,4,0,1,-1,-7,-3,"1/2304"],[8,4,1,0,-1,-7,-3,"1/1024"],[8,5,0,0,-1,-8,-3,"-13/3072"],[8,6,0,0,-1,-9,-3,"-17/144"],[8,7,0,0,-1,-10,-3,"-5/18"],[9,5,0,0,-1,-8,-3,"1/12288"],[9,5,1,0,-1,-8,-3,"-1/3072"],[9,6,0,0,-1,-9,-3,"-13/9216"],[9,7,0,0,-1,-10,-3,"-15/128"],[10,6,0,0,-1,-9,-3,"5/18432"],[10,7,0,0,-1,-10,-3,"-1/144"],[10,8,0,0,-1,-11,-3,"-5/128"],[11,7,0,0,-1,-10,-3,"1/4608"],[11,8,0,0,-1,-11,-3,"-5/768"],[12,9,0,0,-1,-12,-3,"-5/2304"],[1,1,0,0,-1,-4,-3,"-1/3"],[1,2,0,0,0,-5,-3,"-2/9"],[1,2,0,0,-1,-5,-3,"-4/9"],[0,1,0,0,0,-1,-1,"-1/3"],[1,1,0,0,0,-2,-1,"-1/6"],[0,2,0,0,0,-1,-1,"-2/9"],[1,2,0,0,0,-2,-1,"-1/9"],[0,2,0,0,0,-1,-1,"5/18"],[1,2,0,0,0,-2,-1,"5/36"],[0,1,0,0,0,-2,-2,"-1/3"],[1,1,0,0,0,-3,-2,"-1/6"],[0,2,0,0,0,-2,-2,"-2/9"],[1,2,0,0,0,-3,-2,"-1/9"],[0,2,0,0,0,-2,-2,"5/18"],[1,2,0,0,0,-3,-2,"5/36"],[0,1,0,0,0,-3,-3,"-1/3"],[1,1,0,0,0,-4,-3,"-1/6"],[0,2,0,0,0,-3,-3,"-2/9"],[1,2,0,0,0,-4,-3,"-1/9"],[0,2,0,0,0,-3,-3,"5/18"],[1,2,0,0,0,-4,-3,"5/36"]]
d={}
for t in raw:
 ex=tuple(t[:-1]);d[ex]=d.get(ex,Fraction(0))+Fraction(t[-1])
terms=[(c,e)for e,c in d.items()if c]
# combine matching denominator groups with Horner, use term_eval on remaining few.
groups={}
for c,e in terms:groups.setdefault((e[4],e[5]+e[1],e[6]),[]).append((c,e))
preps=[prepare(g)for g in groups.values()]
fun0=fun
def fun(v,preps):return jsum([fun0(v,p)for p in preps])
import sys
N=int(sys.argv[1])if len(sys.argv)>1 else 24
Rl,Ru,Q=integrate(N,preps,batch=2048,near=.2)
Z0=(lo(.1549329853774398),hi(.15493438149590594))
# q singular leading 2/(3A)+4b/(9A), integrate = 7 Z0/9 + 1/(36 pi²)
S=ia(im(ci(Fraction(7,9)),Z0),idiv(ci(Fraction(1,36)),isq(PI)))
D=ia((Rl,Ru),S)
print('aggregate residual',Rl,Ru,'Gauss',Q,'singular integral',S,'FINAL',D,flush=True)
assert D[0]>0
