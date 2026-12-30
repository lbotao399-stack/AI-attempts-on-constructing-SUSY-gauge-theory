from fractions import Fraction as F
from math import factorial,isqrt
import itertools,sys
D=1<<60
def lo_div(a,b):return a//b
def hi_div(a,b):return -((-a)//b)
def make(x):return (x*D,x*D)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 p=[a[i]*b[j] for i in range(2) for j in range(2)]
 return lo_div(min(p),D),hi_div(max(p),D)
def div(a,b):
 assert b[0]>0
 lows=[lo_div(a[i]*D,b[j]) for i in range(2) for j in range(2)]
 highs=[hi_div(a[i]*D,b[j]) for i in range(2) for j in range(2)]
 return min(lows),max(highs)
def sqr(a):
 lo=0 if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2)
 hi=max(a[0]**2,a[1]**2)
 return lo_div(lo,D),hi_div(hi,D)
def sqrt(a):
 assert a[0]>=0
 l=isqrt(a[0]*D);h=isqrt(a[1]*D)
 if h*h<a[1]*D:h+=1
 return l,h
def series_atan(t,N=40):
 q=sum(((-1)**k*t**(2*k+1)/F(2*k+1) for k in range(N)),F(0))
 v=(-1)**N*t**(2*N+1)/F(2*N+1)
 return min(q,q+v),max(q,q+v)
a,b=series_atan(F(1,5));c,d=series_atan(F(1,239));pilo,pihi=16*a-4*d,16*b-4*c
assert F(3)<pilo<pihi<F(22,7)
def series_cos(t,N=30):
 q=sum(((-1)**k*t**(2*k)/factorial(2*k) for k in range(N)),F(0))
 v=(-1)**N*t**(2*N)/factorial(2*N)
 return min(q,q+v),max(q,q+v)
def rational_x(i,n):
 if i in (0,n):return F(i==n),F(i==n)
 a,b=series_cos(pilo*F(i,n));c,d=series_cos(pihi*F(i,n))
 return (1-b)/2,(1-c)/2
def run(n):
 bounds=[rational_x(i,n) for i in range(n+1)]
 cells=[]
 for i in range(n):
  l=bounds[i][0]*D;h=bounds[i+1][1]*D
  cells.append((l.numerator//l.denominator,hi_div(h.numerator,h.denominator)))
 # spatial sums and pair-products
 sp_rows=[]
 for xs in itertools.product(cells,repeat=3):
  ss=add(add(xs[0],xs[1]),xs[2]);u=mul(make(2),ss)
  P=add(add(mul(xs[0],xs[1]),mul(xs[0],xs[2])),mul(xs[1],xs[2]))
  sp_rows.append((ss,u,P))
 tot=0;nzero=0
 for x in cells:
  c0=sub(make(1),mul(make(2),x));s02=mul(make(4),mul(x,sub(make(1),x)))
  for ss,u,P in sp_rows:
   om2=add(add(make(1),mul(make(4),mul(x,u))),mul(make(8),P));om=sqrt(om2)
   t1=div(sub(sub(u,make(2)),mul(make(8),mul(c0,P))),om2)
   t2=div(sub(make(1),mul(make(3),c0)),om)
   t3=neg(div(mul(mul(s02,u),sub(u,make(3))),mul(om2,om)))
   L=div(add(add(t1,t2),t3),make(2))
   h=mul(make(4),add(x,ss));den=mul(h,sqr(add(om,make(1))))
   if den[0]<=0:
    assert L[1]<0
    nzero+=1;continue
   hi=div(mul(make(2),L),den)[1]
   tot+=hi
 assert nzero==1
 bound=F(tot,D*n**4)
 assert bound<0
 print(n,'exact upper',bound,'decimal diagnostic',float(bound),'singular cells',nzero,flush=True)
for n in map(int,sys.argv[1:] or ['16','24']):run(n)

