from fractions import Fraction as Q
from math import factorial,cos,pi
def atan(x):
 a=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(32))
 return a,a+x**65/65
a1,a2=atan(Q(1,5)),atan(Q(1,239))
pilo=16*a1[0]-4*a2[1];pihi=16*a1[1]-4*a2[0]
def lohi_cos(x):
 s=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(22))
 return s,s+x**44/factorial(44)
def sq(t):return (0 if t[0]<=0<=t[1] else min(x*x for x in t),max(x*x for x in t))
def cheb(n):
 return [((lohi_cos(pihi*i/(n+1))[0],lohi_cos(pilo*i/(n+1))[1])) for i in range(1,n+1)]
def poly(t,x):return sum(y*x**k for k,y in enumerate(t))
def Leg(n):
 A=[Q(1)];B=[Q(),Q(1)]
 for j in range(1,n):
  T=[Q()]*(j+2)
  for k,x in enumerate(B):T[k+1]+=Q(2*j+1,j+1)*x
  for k,x in enumerate(A):T[k]-=Q(j,j+1)*x
  A,B=B,T
 return B
def leg_nodes(n):
 t=Leg(n);pj=[j*t[j] for j in range(1,len(t))]
 maxdd=sum(j*(j-1)*abs(t[j]) for j in range(2,len(t)))
 prev=Q(1);ans=[]
 for i in range(1,n+1):
  x=cos(pi*(i-.25)/(n+.5))
  for j in range(15):
   a,b=1.,x
   for l in range(1,n):a,b=b,((2*l+1)*x*b-l*a)/(l+1)
   g=b;p=n*(x*b-a)/(x*x-1);x-=g/p
  g=Q(str(x));D=Q(1,10**11)
  lo,hi=g-D,g+D
  assert -1<lo<hi<prev and poly(t,lo)*poly(t,hi)<0
  # Exact sign bisection to 1e-33. Exact zero root handled.
  while hi-lo>Q(1,10**33):
   mid=(lo+hi)/2;u=poly(t,mid)
   if not u:lo=hi=mid;break
   if u*poly(t,lo)>0:lo=mid
   else:hi=mid
  prev=lo
  x0=(lo+hi)/2;D=(hi-lo)/2
  p0=poly(pj,x0);p2=sq((p0-D*maxdd,p0+D*maxdd));z=sq((lo,hi))
  assert p2[0]>0
  w=(1/((1-z[0])*p2[1]),1/((1-z[1])*p2[0]))
  ans.append(((lo,hi),w))
 return ans
def dec(x,up):
 D=10**30
 z=-(-x*D//1) if up else x*D//1
 return str(z)+ 'e-30'
def emit(t):return ' '.join(dec(x,i) for i,x in enumerate(t))

with open("native48_orbit_shell_twocolor_nodes.txt","w") as f:
 print(124,18,file=f)
 for v in cheb(124):
  sv=sq(v);w=tuple(Q(2,125)*(1-z) for z in sv[::-1])
  print(emit(v),emit(w),file=f)
 for v,w in leg_nodes(18):print(emit(v),emit(w),file=f)
