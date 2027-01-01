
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

def calc(kl,kh,axis=None,origin=False):
 # a_i=1-cos p_i, c_i=cos p_i, h_i=(1+c_i)/2, s_i=sin² p_i
 X,S,C=xinputs(kl,kh)
 c=[];a=[];h=[];s=[]
 for i in range(4):
  cc=(C[0][:,i],C[1][:,i]);sn=(S[0][:,i],S[1][:,i])
  ci_=jc(cc)
  if axis==i and J:
   ci_[1]=ing(sn)
   ci_[2]=im((-.5,-.5),cc)
   ci_[3]=im(ci(1/6),sn)
   ci_[4]=im(ci(1/24),cc)
  c.append(ci_)
  aa=ja(jc(IO),jneg(ci_));aa[0]=(np.maximum(0,aa[0][0]),np.minimum(2,aa[0][1]))
  hh=jscale(ja(jc(IO),ci_),(.5,.5));hh[0]=(np.maximum(0,hh[0][0]),np.minimum(1,hh[0][1]))
  ss=jm(aa,ja(jc((2.,2.)),jneg(aa)));ss[0]=(np.maximum(0,ss[0][0]),np.minimum(1,ss[0][1]))
  a.append(aa);h.append(hh);s.append(ss)
 A=jsum(a);W=ja(jc(IO),jscale(jsum([jm(a[i],a[j]) for i in range(4) for j in range(i+1,4)]),(2.,2.)));W[0]=(np.maximum(1,W[0][0]),np.minimum(49,W[0][1]))
 X_=jscale(A,(2.,2.))
 if origin:
  assert J==0
  y=[jc((0.,1.)) for i in range(4)]
 else:
  invX=jinv(X_);y=[jm(si,invX) for si in s]
  for yi in y: yi[0]=(np.maximum(0,yi[0][0]),np.minimum(1,yi[0][1]))
 A0=jsum(a[1:]);A1=jsum([a[0],a[2],a[3]])
 W2=jpow(W,2)
 R=jsum([jscale(jprod([s[0],jpow(A0,2),A1]),(-15.,-15.)),jscale(jprod([W,c[0],A0,A1]),(3.,3.)),jscale(jprod([W,s[0],A0]),(6.,6.)),jneg(jm(W2,c[0]))])
 T0=jsum([R,jscale(jprod([c[0],W,ja(jscale(jm(A0,A1),(3.,3.)),jneg(W))]),(2.,2.)),jm(W2,A1)])
 T1=ja(jm(s[1],R),jprod([c[1],W,ja(jscale(jprod([s[0],jpow(A0,2)]),(3.,3.)),jneg(jprod([W,c[0],A0])))]))
 P=jsum([jscale(jm(h[0],y[1]),(-2.,-2.)),jscale(jm(h[1],y[0]),(-2.,-2.)),jscale(jm(h[2],y[3]),(2.,2.)),jscale(jm(h[3],y[2]),(2.,2.)),jneg(jm(h[0],y[3])),jm(h[1],y[2]),jm(h[2],y[1]),jneg(jm(h[3],y[0])),jneg(jm(h[0],y[2])),jm(h[1],y[3]),jneg(jm(h[2],y[0])),jm(h[3],y[1])])
 numer=jsum([jscale(jprod([ja(h[2],h[3]),y[0],s[1],T0]),(2.,2.)),jneg(jprod([ja(h[0],h[3]),y[2],s[1],R])),jneg(jprod([ja(h[0],h[2]),y[3],s[1],R])),jm(T1,P)])
 return jscale(jprod([numer,jpow(W,-3),jinv(jsqrt(W))]),ci(1/3))
def intervals(indices,N):
 kl=np.maximum(0,lo(PI[0]*lo(indices.astype(float)/N)))
 kh=hi(PI[1]*hi((indices+1).astype(float)/N))
 return kl,kh
def nodes(ii,N):
 root=isqrt((3.,3.));d=ii0(im((2.,2.),root));gp=ia((.5,.5),d);gm=ia((.5,.5),ing(d))
 for ss in it.product(range(2),repeat=4):
  l=[];u=[]
  for j,s in enumerate(ss):
   g=gp if s else gm;kk=ii[:,j].astype(float);xx=im(PI,idiv(ia((kk,kk),g),(float(N),float(N))))
   l.append(xx[0]);u.append(xx[1])
  yield np.stack(l,axis=1),np.stack(u,axis=1)
def box(ii,N,batch=512):
 global J
 res=[]
 ee=hi(PI[1]/N);errcoef=hi(hi(hi(ee*ee)*hi(ee*ee))*hi(1/180)) # h^4/180 * coefficient4? exact normalized Gauss error h^4/4320 f'''' = h^4/180 coefficient4.
 for start in range(0,len(ii),batch):
  idx=ii[start:start+batch];kl,kh=intervals(idx,N);origin=np.sum(idx,axis=1)==0
  J=0;cl=np.empty(len(idx));cu=cl.copy()
  if origin.any():cl[origin],cu[origin]=calc(kl[origin],kh[origin],origin=True)[0]
  if (~origin).any():cl[~origin],cu[~origin]=calc(kl[~origin],kh[~origin])[0]
  q=IZ
  for l,u in nodes(idx,N):q=ia(q,im((1/16,1/16),calc(l,u)[0]))
  ex=np.full(len(idx),np.inf);use=~origin
  if use.any():
   J=4;dsum=np.zeros(use.sum())
   for ax in range(4):
    jet=calc(kl[use],kh[use],axis=ax);dsum=hi(dsum+np.maximum(abs(jet[4][0]),abs(jet[4][1])))
   ex[use]=hi(errcoef*dsum)
  ll=np.maximum(cl,lo(q[0]-ex));uu=np.minimum(cu,hi(q[1]+ex));assert np.all(ll<=uu)
  res.append(np.stack([ll,uu,(q[0]+q[1])/2],axis=1))
 return np.concatenate(res,axis=0)
def integrate(N,rounds=1,cap=2000):
 # only symmetry swap axes2,3, retained recursively
 ii=np.array([(a,b,c,d) for a in range(N) for b in range(N) for c in range(N) for d in range(c,N)],int)
 bb=box(ii,N);weights=np.where(ii[:,2]==ii[:,3],1,2)
 vols=weights.astype(float)/N**4
 for r in range(rounds+1):
  l=0.;u=0.
  for x,y,z in zip(bb[:,0],bb[:,1],vols):
   iv=im((x,y),(lo(z),hi(z)));l=lo(l+iv[0]);u=hi(u+iv[1])
  print('ROUND',N,r,'boxes',len(bb),'interval',l,u,'mid',np.sum(bb[:,2]*vols),flush=True)
  if l>0 or u<0 or r==rounds:break
  # adaptive cells selected from current finest group only (can refine mixed by storing N each)
  order=np.argsort((bb[:,1]-bb[:,0])*vols)[-min(cap,len(bb)):];keep=np.ones(len(bb),bool);keep[order]=False
  old=ii[order];child=np.array([2*row+dd for row in old for dd in it.product(range(2),repeat=4) if row[2]!=row[3] or dd[2]<=dd[3]],int)
  new=box(child,N*2)
  vv=np.where(child[:,2]==child[:,3],1,2)/(N*2)**4
  bb=np.concatenate([bb[keep],new]);vols=np.concatenate([vols[keep],vv])
  # use fresh adaptive only once; preserve indices for possible next level separately
  if r+1<rounds: raise AssertionError('mixed depth adaptation not yet implemented')
if __name__=='__main__':
 import sys
 integrate(int(sys.argv[1]) if len(sys.argv)>1 else 12,1,2000)
