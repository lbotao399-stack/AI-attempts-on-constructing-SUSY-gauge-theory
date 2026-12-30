
import numpy as np, itertools, math
pi=np.pi
# Outward binary64 operations. Active endpoint trig uses directed Taylor series; rational coefficients and exact aggregate endpoint sums.
class I:
 def __init__(self,l,h=None): self.l=np.asarray(l);self.h=np.asarray(l if h is None else h)
 def __add__(a,b):
  b=iv(b);return I(np.nextafter(a.l+b.l,-np.inf),np.nextafter(a.h+b.h,np.inf))
 __radd__=__add__
 def __neg__(a):return I(-a.h,-a.l)
 def __sub__(a,b):return a+-iv(b)
 def __rsub__(a,b):return iv(b)+-a
 def __mul__(a,b):
  b=iv(b);p=np.array([a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]);return I(np.nextafter(p.min(0),-np.inf),np.nextafter(p.max(0),np.inf))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=iv(b);assert np.all((b.l>0)|(b.h<0)), (b.l.min(),b.h.max());return a*I(np.nextafter(1/b.h,-np.inf),np.nextafter(1/b.l,np.inf))
 def __rtruediv__(a,b):return iv(b)/a
 def sq(a):
  lo=np.where((a.l<=0)&(a.h>=0),0,np.minimum(a.l*a.l,a.h*a.h));hi=np.maximum(a.l*a.l,a.h*a.h);return I(np.maximum(0,np.nextafter(lo,-np.inf)),np.nextafter(hi,np.inf))
 def __pow__(a,n):
  if n==0:return iv(1)
  if n%2==0:return a.sq()**(n//2) if n>2 else a.sq()
  return a*(a**(n-1))
def iv(x):return x if isinstance(x,I) else I(x)
def pad(l,h):return I(l-2e-13,h+2e-13)
def sinc(p):return np.sinc(p/(2*pi))
def dsinc(p):
 x=p/2
 return np.where(abs(x)<1e-3,(-x/3+x**3/30-x**5/840)/2,(x*np.cos(x)-np.sin(x))/(2*x*x))
def sumI(a):return sum(a,iv(0))
def dot(a,b):return sumI([x*y for x,y in zip(a,b)])


# Rigorous Taylor endpoint enclosures with outward binary arithmetic.
# Convergent alternating series on 0<=p<=pi+1e-14. Bound omitted term by 1e-20.
def sc_endpoint(p,der=False):
 x=I(p)*.5
 if der: term=-x/6; acc=term
 else: term=I(np.ones_like(p)); acc=term
 # sum n=0..14 (sinc) or n=1..15 (d/dp sinc)
 for n in range(1,15):
  if der:term=term*(-x.sq())*(n+1)/n/((2*n+2)*(2*n+3))
  else:term=term*(-x.sq())/((2*n)*(2*n+1))
  acc=acc+term
 return I(np.nextafter(acc.l-1e-20,-np.inf),np.nextafter(acc.h+1e-20,np.inf))
def sc_box(x,der=False):
 low=sc_endpoint(x.h,der);high=sc_endpoint(x.l,der)
 return I(low.l,high.h)
def sin_box(x):
 lo=sc_endpoint(x.l)*I(x.l)*.5;hi=sc_endpoint(x.h)*I(x.h)*.5
 return I(np.maximum(0,lo.l),np.minimum(1,hi.h+2e-15))


from fractions import Fraction
# Exact rational Machin enclosure of pi; atan alternating remainder.
def atan_bounds(q):
 terms=sum((Fraction((-1)**n,(2*n+1)*q**(2*n+1)) for n in range(20)),Fraction(0))
 err=Fraction(1,41*q**41)
 return terms,terms+err
a0,a1=atan_bounds(5);b0,b1=atan_bounds(239)
pi0=16*a0-4*b1;pi1=16*a1-4*b0
assert Fraction.from_float(3.141592653589792)<pi0<pi1<Fraction.from_float(3.141592653589794)
# All trig arguments in this proof: sinc |x|<=1.571, endpoint sin/cos |x|<=3.6.
assert Fraction(16,10)**30/Fraction(math.factorial(31))<Fraction(1,10**20)
assert 16*Fraction(16,10)**31/Fraction(math.factorial(33))<Fraction(1,10**20)
assert Fraction(36,10)**46/Fraction(math.factorial(46))<Fraction(1,10**24)
assert Fraction(36,10)**47/Fraction(math.factorial(47))<Fraction(1,10**24)
assert Fraction(36,10)**50/Fraction(math.factorial(50))<Fraction(1,10**24)
Acoef=[Fraction('5401/72576'),Fraction('218551/3483648'),Fraction('12293/311040'),Fraction('102479/5806080'),Fraction('-1/3888'),Fraction('-433/31104'),Fraction('-5/216'),Fraction('-863/31104'),Fraction('-8563/311040'),Fraction('-79/3456'),Fraction('-5117/311040'),Fraction('-343/31104'),Fraction('-1/144'),Fraction('-125/31104'),Fraction('-1/486'),Fraction('-1/1152'),Fraction('-1/3888'),Fraction('-1/31104'),Fraction('0')]
Bcoef=[Fraction('0'),Fraction('1277/181440'),Fraction('58043/7257600'),Fraction('25199/3628800'),Fraction('5/864'),Fraction('1/216'),Fraction('1/288'),Fraction('1/432'),Fraction('169/145152'),Fraction('31/120960'),Fraction('1/145152'),Fraction('0')]
def const(c):
 c=float(c);return I(np.nextafter(c,-np.inf),np.nextafter(c,np.inf))
def cos_sin_center(x):
 # rigorous Taylor series at exact binary midpoint x<=pi
 xx=I(x);q=xx.sq();ct=I(np.ones_like(x));st=xx;co=ct;si=st
 for n in range(1,23):
  ct=ct*(-q)/((2*n-1)*(2*n));st=st*(-q)/((2*n)*(2*n+1));co=co+ct;si=si+st
 return I(np.nextafter(co.l-1e-24,-np.inf),np.nextafter(co.h+1e-24,np.inf)),I(np.nextafter(si.l-1e-24,-np.inf),np.nextafter(si.h+1e-24,np.inf))
def poly_ranges(lo,hi):
 mid=(lo+hi)/2;hh=I(lo)-I(mid);kk=I(hi)-I(mid);delta=I(hh.l,kk.h);rad=np.maximum(abs(delta.l),abs(delta.h))
 co,si=cos_sin_center(mid);cs=[iv(1)];ss=[iv(0)]
 for n in range(1,19):
  cs.append(cs[-1]*co-ss[-1]*si);ss.append(ss[-1]*co+cs[-2]*si)
 def deriv(k,coef,kind):
  out=const(coef[0]) if k==0 and kind=='cos' else iv(0)
  for n in range(1,len(coef)):
   phase=(k+(0 if kind=='cos' else -1))%4
   val=[cs[n],-ss[n],-cs[n],ss[n]][phase]
   out=out+2*const(coef[n])*(n**k)*val
  return out
 def series(coeff,kind):
  out=iv(0)
  for k in range(9):out=out+deriv(k,coeff,kind)*(delta**k)/math.factorial(k)
  rem=float(2*sum(abs(v)*n**9 for n,v in enumerate(coeff)))*rad**9/math.factorial(9)*(1+1e-12)
  return I(np.nextafter(out.l-rem,-np.inf),np.nextafter(out.h+rem,np.inf))
 gg=series(Acoef,'cos');gm=series([-v for v in Bcoef],'sin')
 return I(np.maximum(0,gg.l),gg.h),gm

Cc=[(n*Acoef[n]/2 if n<len(Acoef) else Fraction(0))-(Bcoef[n] if n<len(Bcoef) else Fraction(0)) for n in range(len(Acoef))]
def trigI(xx):
 q=xx.sq();ct=I(np.ones_like(xx.l));st=xx;co=ct;si=st
 for n in range(1,25):
  ct=ct*(-q)/((2*n-1)*(2*n));st=st*(-q)/((2*n)*(2*n+1));co=co+ct;si=si+st
 return I(np.nextafter(co.l-1e-24,-np.inf),np.nextafter(co.h+1e-24,np.inf)),I(np.nextafter(si.l-1e-24,-np.inf),np.nextafter(si.h+1e-24,np.inf))
def weights_exact(N):
 pp=I(3.141592653589792,3.141592653589794)
 lo=I(np.arange(N))*pp/N;hi=I(np.arange(1,N+1))*pp/N;mid=I(np.arange(N)+.5)*pp/N;hh=pp/(2*N)
 cc,ss=trigI(mid);cs=[iv(1)];sn=[iv(0)]
 for n in range(1,19):cs.append(cs[-1]*cc-sn[-1]*ss);sn.append(sn[-1]*cc+cs[-2]*ss)
 gm=const(Acoef[0]);gmo=iv(0);cm=iv(0);cmo=iv(0)
 for n in range(1,len(Acoef)):
  ch,sh=trigI(hh*n);q=sh/(hh*n);r=-ch/n+sh/(n*n*hh)
  gm=gm+2*const(Acoef[n])*cs[n]*q;gmo=gmo-2*const(Acoef[n])*sn[n]*r
  cm=cm+2*const(Cc[n])*sn[n]*q;cmo=cmo+2*const(Cc[n])*cs[n]*r
 # C range from Taylor at midpoint, with exact coefficient intervals (derivative order 8)
 delta=I(-hh.h,hh.h);cr=iv(0)
 for k in range(9):
  dd=iv(0);phase=(k-1)%4
  for n in range(1,len(Cc)):dd=dd+2*const(Cc[n])*(n**k)*[cs[n],-sn[n],-cs[n],sn[n]][phase]
  cr=cr+dd*(delta**k)/math.factorial(k)
 rem=float(2*sum(abs(v)*n**9 for n,v in enumerate(Cc)))*hh.h**9/math.factorial(9)*(1+1e-12)
 cr=I(np.nextafter(cr.l-rem,-np.inf),np.nextafter(cr.h+rem,np.inf))
 return lo,hi,mid,hh,gm,gmo,cm,cmo,cr
def primary(p):
 co=[sc_box(x) for x in p];cp=[sc_box(x,True) for x in p]
 t=co[0]**8*co[1]**8*co[2]**8*co[3]**8;tj=[]
 for j in range(4):
  a=8*co[j]**7*cp[j]
  for k in range(4):
   if k!=j:a=a*co[k]**8
  tj.append(a)
 s=sumI([x.sq() for x in p]);H=s+4*t.sq();Hj=[2*p[j]+8*t*tj[j] for j in range(4)];phi=4*t**3/H.sq();phij=[12*t.sq()*tj[j]/H.sq()-8*t**3*Hj[j]/H**3 for j in range(4)]
 h=[2*t*p[i]/H for i in range(4)];hj=[[2*(tj[j]*p[i]+t*(i==j))/H-2*t*p[i]*Hj[j]/H.sq() for j in range(4)] for i in range(4)]
 return phi,phij,h,hj
def pick(a,ix):return I(np.broadcast_to(a.l,(N,))[ix],np.broadcast_to(a.h,(N,))[ix])
def absmax(x):return np.maximum(abs(x.l),abs(x.h))

def diff_box(p,GG,CC):
 co=[sc_box(x) for x in p];sin=[sin_box(x) for x in p];t=co[0]**8*co[1]**8*co[2]**8*co[3]**8;s=sumI([x.sq() for x in p]);H0=s+4*t.sq()
 tab=[]
 for k in range(4):
  rows={}
  for n in [-1,0,1]:
   u=p[k]+I(3.141592653589792,3.141592653589794)*(2*n)
   b=co[k] if n==0 else 2*sin[k]/u; rows[n]=(u,b**8)
  tab.append(rows)
 va=[iv(0) for j in range(4)]
 for alias in itertools.product([-1,0,1],repeat=4):
  if alias==(0,0,0,0):continue
  u,ts=zip(*[tab[k][alias[k]] for k in range(4)]);w=ts[0]*ts[1]*ts[2]*ts[3];ss=sumI([x.sq() for x in u]);ww=2*w/ss
  for j in range(4):va[j]=va[j]+ww*u[j]
 sn=np.stack([np.minimum(2,2*x.h+1e-14) for x in sin],axis=1);den=3.141592653589792
 st=2*(1.5**(-8)+1.5**(-7)/7)*(2*den)**(-8);at=sn**8*st;a1=2*(sn/den)**8;tot=1+a1+at
 mass=sum(at[:,j]*np.prod(tot[:,[k for k in range(4) if k!=j]],axis=1) for j in range(4));eps=2*mass/(3*den)*(1+1e-12)
 va=[I(np.nextafter(x.l-eps,-np.inf),np.nextafter(x.h+eps,np.inf)) for x in va]
 av=dot(p,va);dH=4*t*av+s*sumI([x.sq() for x in va]);H=H0+dH;vanorm=np.nextafter(np.sqrt(sumI([x.sq() for x in va]).h),np.inf);pnorm=np.nextafter(np.sqrt(s.h),np.inf)
 Blow=I(np.maximum(0,(2*I(t.l)-I(pnorm)*I(vanorm)).l)).sq().l;H=I(np.maximum(H.l,(I(s.l)+I(Blow)).l),H.h)
 difphi=t*((-4*t*av-av.sq())/H.sq()+4*t.sq()*dH*(H+H0)/(H.sq()*H0.sq()))
 # actual primary negative piece only: ignore extra nonnegative A_alias; upper correction
 out=4*GG*difphi
 for i in range(4):
  dh=(s*va[i]*H0-2*t*p[i]*dH)/(H*H0);out=out+CC[i]*dh
 return out
for N in [16]:
 lo,hi,mid,hh,gm,gmo,cm,cmo,cr=weights_exact(N);Gg,_=poly_ranges(lo.l,hi.h)
 import collections
 ar=np.array(list(itertools.combinations_with_replacement(range(N),4)));mult=np.array([24//math.prod(math.factorial(v) for v in collections.Counter(t).values()) for t in ar]);lower=Fraction(0);upper=Fraction(0)
 for j in range(0,len(ar),5000):
  ix=ar[j:j+5000];m=mult[j:j+5000];p=[I(np.maximum(0,lo.l[ix[:,k]]),hi.h[ix[:,k]]) for k in range(4)];GG=sumI([pick(Gg,ix[:,k]) for k in range(4)]);CC=[pick(cr,ix[:,k]) for k in range(4)]
  val=diff_box(p,GG,CC);upper+=sum((Fraction.from_float(float(x))*int(w) for x,w in zip(val.h,m)),Fraction(0))/N**4;lower+=sum((Fraction.from_float(float(x))*int(w) for x,w in zip(val.l,m)),Fraction(0))/N**4
 print('alias correction exact-sum interval',N,len(ar),float(lower),float(upper),'upper<.000233',upper<Fraction(233,1000000),flush=True)
 if upper<.001:break
