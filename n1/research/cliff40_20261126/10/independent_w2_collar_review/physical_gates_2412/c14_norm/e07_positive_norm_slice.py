from fractions import Fraction as Q
from math import factorial
from collections import Counter
def fused(x,y):
 z=Counter()
 for a,m in x.items():
  for b,n in y.items():
   for c in range(abs(a-b),a+b+1,2):z[c]+=m*n
 return z
f=fused({0:2,2:2},{0:2,2:2}); assert f=={0:8,2:12,4:4}
assert fused({4:1},{4:1})[0]==1
def I(n,N=160):
 a=Q(4**n,factorial(n));s=a
 for k in range(1,N+1):a*=Q(16,k*(k+n));s+=a
 return s,s+a*Q(16,(N+1)*(n+N+1))/(1-Q(16,(N+2)*(n+N+2)))
u=(I(5)[0]/I(1)[1],I(5)[1]/I(1)[0])
assert Q('.21390735558321147')<u[0]<=u[1]<Q('.21390735558321149')
assert Q(24,3)+3*Q(24**2,16**2)==Q(59,4)
print('native screened n4 physical heat u4',float(u[0]),'one-cut same-port joint norm',Q(59,4))
# Verification of the exact input Gram identity with noncommuting positive M and label projection.
M=[[Q(2),Q(1)],[Q(1),Q(2)]]
PR=[[Q(4,5),Q(2,5)],[Q(2,5),Q(1,5)]]
assert [sum(M[0][k]*(Q(i==k)-PR[k][i]) for k in range(2))for i in range(2)]==[0,0]
assert M[0][1]!=0
print('noncommuting Gram control: P M (I-P_R)=0, but P M (I-P) != 0')
