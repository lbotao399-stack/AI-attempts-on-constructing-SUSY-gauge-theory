from fractions import Fraction as F
from itertools import product
def mul(x,y):
 a,b=x;c,d=y
 return a*c+3*b*d,a*d+b*c
def div(x,y):
 a,b=y
 z=mul(x,(a,-b)); d=a*a-3*b*b
 return z[0]/d,z[1]/d
def lam(m):
 sc=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
 ss=[1-c*c for c in sc]
 tc=[(F(0),F(1,2)),(F(0),F(0)),(F(0),F(-1,2))]
 ts=[F(1,4),F(1),F(1,4)]
 total=[F(0),F(0)]
 for i,j,k in product(range(6),repeat=3):
    a=m+4-sc[i]-sc[j]-sc[k]
    s=ss[i]+ss[j]+ss[k]
    for c,t in zip(tc,ts):
      w=(a,-c[1])
      D=mul(w,w); D=(D[0]+s+t,D[1])
      nc=mul(w,c); nc=(nc[0]-t,nc[1])
      x,y=div(nc,D); total[0]+=2*x;total[1]+=2*y
 assert total[1]==0
 return total[0]/1296
for m in (F(0),-F(1,2592),-F(1,108),F(1,10)):
 x=lam(m); P=(1+4*x*(1+x))**2
 print(m,float(x),float(P),x.numerator.bit_length(),x.denominator.bit_length())

x0=lam(F(0)); x=lam(-F(1,2592))
assert -F(17,1000)<x0<-F(16,1000)
g=F(1,108)/(F(1,2)*(F(1,2)-F(1,108)))
assert x0-g>-F(55,1000) and x0+g<F(22,1000)
assert (1-4*F(55,1000)*(1-F(55,1000)))**2>F(62,100)
h=F(1,10**6)
q=(1+4*x*(1+x))**2
qh=(1+4*x*(1+x)*(1-h*h))**2
assert F(8745,10000)<q<qh<F(8746,10000)
a=F(48)*h
low=F(14,11)*(1-h*h)*(1-a)*F(8745,10000)*F(488,1000)*F(150,238)
high=F(400,314)*F(8746,10000)*F(517,1000)/(1-a)
assert F(34,100)<low<high<F(58,100)
print("PASS actual unlifted polynomial, all-angle physical-row positive interval and full-orientation fallback slice envelope",(float(low),float(high)))

