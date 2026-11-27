from fractions import Fraction as Q
from math import factorial
def I(n,N=160):
 a=Q(4**n,factorial(n)); s=a
 for j in range(1,N+1):a*=Q(16,j*(n+j));s+=a
 return s,s+a*Q(16,(N+1)*(n+N+1))/(1-Q(16,(N+2)*(n+N+2)))
base=I(1)
for n in (2,4,20,64):
 a,b=I(n+1); k=(a/base[1])**4,(b/base[0])**4
 cap=Q(n*(n+2),64) # (1/(2 beta sqrt(2kappa)))^2
 assert k[0]>0 and k[0]<=k[1]
 print('native physical plaquette highest weight',n,'heat eigen',float(k[0]),'uncompensated two-sided relative norm sq',cap)
assert Q(2*(2+2),64)==Q(1,8)
