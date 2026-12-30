
import numpy as np, math
PI=(np.nextafter(np.pi,-np.inf),np.nextafter(np.pi,np.inf))
def lo(x):return np.nextafter(x,-np.inf)
def hi(x):return np.nextafter(x,np.inf)
def ia(a,b):return lo(a[0]+b[0]),hi(a[1]+b[1])
def neg(a):return -a[1],-a[0]
def im(a,b):
 x=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
 return lo(np.minimum.reduce(x)),hi(np.maximum.reduce(x))
def inv(a):
 assert np.all(a[0]>0)
 return lo(1/a[1]),hi(1/a[0])
def idiv(a,b):return im(a,inv(b))
def ci(x):return lo(float(x)),hi(float(x))
def powi(a,n):
 r=(1.,1.);x=a
 while n:
  if n&1:r=im(r,x)
  n//=2
  if n:x=im(x,x)
 return r
def exp_neg(x):
 # x>=0 up to 40; scale to [-.625,0], Taylor to 24; absolute tail < e*.625^25/25!
 y=im(x,(-1/64,-1/64));term=(1.,1.);r=term
 for j in range(1,25):term=idiv(im(term,y),(float(j),float(j)));r=ia(r,term)
 rem=1e-28 # .625^25*3/25! < 1.6e-30
 r=ia(r,(-rem,rem));return powi(r,64)
def u_small(t):
 t=(lo(t),hi(t));x=im(t,t);term=(1.,1.);r=term
 for n in range(1,121):
  term=idiv(im(term,x),(float(n*n),float(n*n)));r=ia(r,term)
 # ratio <=400/121² < .028, tail <= next/(1−.028)
 nxt=idiv(im(term,x),(121.**2,121.**2));r=ia(r,(0.,hi(nxt[1]/.97)))
 return im(r,exp_neg(im((2.,2.),t)))
def u_large(t):
 t=(lo(t),hi(t))
 base=idiv((1.,1.),im((2.,2.),(lo(np.sqrt(im(PI,t)[0])),hi(np.sqrt(im(PI,t)[1])))))
 # full polynomial moments coefficient a_n=(binom(2n,n)/16^n)* (2n-1)!!/2^n ; since binomial expansion (1-y²/4)^−1/2
 # relative to base: coeff n=1 1/(16t), yes
 term=(1.,1.);poly=term
 for n in range(1,9):
  # ratio ((2n−1)^2)/(16 n) 1/t
  term=idiv(im(term,ci((2*n-1)**2/(16*n))),t)
  poly=ia(poly,term)
 # on y<=1, remainder <= 4/3 next term; integrate full moments
 nxt=idiv(im(term,ci(17**2/(16*9))),t)
 upper=im(base,ia(poly,(0.,hi(4*nxt[1]/3))))
 # tail of polynomial y>=1 <= e^{-t/2} * integral with t/2
 # e^-t/2 ≤ exp(-t/2) evaluated via exp_neg if t<=80; for large use 2^-floor(t/2) bound, safe.
 tmid=(t[0]+t[1])/2
 e=np.empty_like(tmid);sel=tmid<80;e[sel]=exp_neg((t[0][sel]/2,t[1][sel]/2))[1];e[~sel]=np.exp2(-np.floor(t[0][~sel]/2));e[~sel]=np.maximum(e[~sel],np.nextafter(0.,1.))
 base2=hi(hi(np.sqrt(2))*base[1]);p2=1.;term2=1.
 # crude upper polymer moments at t/2, all outward
 for n in range(1,9):
  term2=hi(hi(hi(term2*hi((2*n-1)**2/(16*n)))*2)/t[0]);p2=hi(p2+term2)
 tail=hi(hi(e*base2)*p2)
 lower=lo(im(base,poly)[0]-tail)
 # actual y>=1 integral ≤ e^-t (normalized ∫_1² factor <=1), use e^-t ≤ (e^-t/2)^2
 up=hi(upper[1]+hi(e*e))
 return lower,up
def uiv(t):
 t=np.asarray(t);a=np.empty_like(t);b=np.empty_like(t);m=t<=20
 a[m],b[m]=u_small(t[m]);a[~m],b[~m]=u_large(t[~m]);return a,b
# convex decreasing completely monotone u^4: midpoint lower, trapezoid upper.
T=100000.
x=np.concatenate([np.linspace(0,1,1001),np.exp(np.linspace(0,np.log(T),12001))[1:]])
x[-1]=T
h=x[1:]-x[:-1];mid=(x[1:]+x[:-1])/2
fl,fu=powi(uiv(x),4);ml,mu=powi(uiv(mid),4)
lower=0.;upper=0.
for v in lo(lo(h)*ml):lower=lo(lower+v)
for v in hi(hi(h)*hi(hi(fu[:-1]+fu[1:])/2)):upper=hi(upper+v)
tail=hi(hi(PI[1]*PI[1])/(256*T))
print('Z0 directed certificate',lower,hi(upper+tail),'width',hi(upper+tail)-lower)
