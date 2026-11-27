from fractions import Fraction as F
from math import factorial,comb
from count import roster,N
import json
def ln_small(x,n=31):
 z=(x-1)/(x+1)
 val=2*sum(z**(2*j+1)/(2*j+1) for j in range(n+1))
 return val,val+2*z**(2*n+3)/((2*n+3)*(1-z*z))
L2=ln_small(F(2))
def ln(x):
 assert x>=1
 k=0
 while x>=2:x/=2;k+=1
 z=(x*10**24).__floor__()
 l,_=ln_small(F(z,10**24));_,h=ln_small(F(z+1,10**24))
 return l+k*L2[0],h+k*L2[1]
def bessel(n,x,J=100):
 h=F(x,2)**n/factorial(n); s=h
 for j in range(1,J+1): h*=F(x*x,4*j*(j+n));s+=h
 h*=F(x*x,4*(J+1)*(J+1+n))
 return s,s+h/(1-F(x*x,4*(J+2)*(J+2+n)))
k=29
i,iu=bessel(1,k);a,au=bessel(2,k)
mu=a/iu; muh=au/i
z=F(2,k)*i
V=N**3
p8=8*sum(n*mu**j for j,n in roster.items())/(3*V)-F(2*V+1,3*V)*(k*muh-ln(z)[0])
def mg(n):return F(0) if n%2 else F(comb(n,n//2),4**(n//2)*(n//2+1))
f=[F(9,2),F(24),F(-18)]
t=[F(1)]; z0=F(0); J=192
for n in range(J+1):
 z0+=sum(a*mg(j) for j,a in enumerate(t))
 c=[F(0)]*(len(t)+2)
 for j,a in enumerate(t):
  for x,b in enumerate(f): c[j+x]+=a*b/(n+1)
 t=c
b=F(93,2)
r=b**(J+1)/factorial(J+1)/(1-b/(J+2))
l,u=z0-r,z0+r
p8neg=(ln(u)[1]+(F(25,2)-ln(l)[0])/N**2)/3
ch=(p8-p8neg)/F(3,2)
v=(3-ch)/4
upper=(12+F(3,1259712))*v
assert p8>F('4.42560') and ch>F('.543') and upper<F('7.371')
print(json.dumps({'p_fundamental_lower':float(p8),'p_minus_1p5_adjoint_upper':float(p8neg),'ambient_adjoint_plaquette_lower':float(ch),'ambient_v_upper':float(v),'corresponding_B_upper':float(upper),'gate_rejected':False},indent=2))
