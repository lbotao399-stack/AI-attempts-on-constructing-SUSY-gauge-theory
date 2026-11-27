from fractions import Fraction as F
from math import isqrt
def lg2(x):
 k=0
 while 2**k<x:k+=1
 return k
def sq(x):
 d=1<<48; k=isqrt(x.numerator*d*d//x.denominator)
 return F(k+(k*k*x.denominator!=x.numerator*d*d),d)
def known(n,T,var,J=111,alpha=F(1,20)):
 if type(n) is not int or n<1 or T<=0 or not 0<=var<=T*T or J<1 or not 0<alpha<1:raise ValueError("bad bound")
 k=lg2(F(2*J)/alpha)
 b=F(2*T*k,3*n)
 return b+sq(F(2)*var*k/n+b*b)
def empirical(x,T,J=111,groups=2,alpha=F(1,20)):
 x=list(map(F,x)); n=len(x)
 if n<2 or T<=0 or J<1 or groups<1 or not 0<alpha<1 or any(abs(y)>T for y in x):raise ValueError("bad bound")
 k=lg2(F(4*J*groups)/alpha); mu=sum(x)/n
 s2=sum((y-mu)**2 for y in x)/(n-1)
 return sq(2*s2*k/n)+F(14*T*k,3*(n-1))
if __name__=="__main__":
 T=220_455_394; variance=F(1,10**8)
 for n in (8,1024,10**6,10**9,10**12,10**14):
  print(n,float(known(n,T,variance)),float(empirical([0]*4,T)) if n==8 else None)
 assert F(13,6)<=known(8,1,F(0))<F(13,6)+F(1,1<<48)
