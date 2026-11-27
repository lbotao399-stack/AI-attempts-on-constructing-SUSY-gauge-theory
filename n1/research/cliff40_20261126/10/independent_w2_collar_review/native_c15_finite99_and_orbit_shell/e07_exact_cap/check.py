from fractions import Fraction as F
from math import factorial
import json
A=F(1,50);B=F(1,25);r=F(3,14)
assert r-r**3/6>F(1,5) and 10*r*r<F(1,2)
assert A>F(1,64)
def beta_pi(s,m):return F(factorial(2*s)*factorial(2*m),4**(s+m)*factorial(s)*factorial(m)*factorial(s+m))
def ldlt(M):
 M=[a.copy() for a in M];d=[]
 for k in range(len(M)):
  assert M[k][k]>0
  x=M[k][k];d.append(x)
  for i in range(k+1,len(M)):
   for j in range(k+1,len(M)):M[i][j]-=M[i][k]*M[k][j]/x
 return d
rows=[]
for ell in range(5):
 s=ell%2;k=(4-ell-s)//2+1
 C=[[F(24,25)*F(1,8)*A**ell*(B**(i+j+1)-A**(i+j+1))/F(i+j+1) for j in range(k)] for i in range(k)]
 T=[[4*beta_pi(s,ell+1+i+j) for j in range(k)] for i in range(k)]
 assert k in (1,2,3)
 d=ldlt([[C[i][j]-F(1,10**12)*T[i][j] for j in range(k)] for i in range(k)])
 rows.append([ell,k,[str(x) for x in d]])
c=F(1,2*10**12)
a=x=F(1)
for k in range(1,65):x=x*8/k;a+=x
assert a+x*8/F(65)/(1-F(8,66))<2981
assert c*c / 2981**12>F(1,10**67)
assert c*c/(2981**12*165**2)>F(1,10**71)
print(json.dumps({'SO3_Gauss_cap_blocks_LDLT':rows,'conditional_native_full_AP_vs_pair_Haar_gt':'1e-67','conditional_AP_vs_native_spatial_Wilson_gt':'1e-71','scope':'genuine projected quadratic source, not G1'}))

