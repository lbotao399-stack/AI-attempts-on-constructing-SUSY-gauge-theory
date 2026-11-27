from fractions import Fraction as Q
from math import factorial
def atan(x):
 a=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(32))
 return a,a+x**65/65
a,b=atan(Q(1,5)),atan(Q(1,239))
pi=(16*a[0]-4*b[1],16*a[1]-4*b[0])
def cs(x):return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(22))
def dec(x,up):
 q=x*10**30; i=-((-q.numerator)//q.denominator) if up else q.numerator//q.denominator
 return str(i)+'e-30'
n=60
print(n)
for i in range(1,n+1):
 a,b=(v*i/(n+1) for v in pi)
 x,y=cs(b),cs(a)+a**44/factorial(44)
 mx=max(x*x,y*y)
 mn=0 if x<=0<=y else min(x*x,y*y)
 print(dec(x,0),dec(y,1),dec(Q(2,n+1)*(1-mx),0),dec(Q(2,n+1)*(1-mn),1))
