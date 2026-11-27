from fractions import Fraction as Q
from math import factorial
from decimal import Decimal as D, localcontext

def bessel(n,beta,N=256):
 a=Q(beta,2)**n/factorial(n); s=a
 for j in range(1,N+1):
  a*=Q(beta**2,4*j*(j+n)); s+=a
 r=Q(beta**2,4*(N+1)*(N+1+n)); rp=Q(beta**2,4*(N+2)*(N+2+n))
 assert 0<rp<1
 return s,s+a*r/(1-rp)
def ratio(num,den):return num[0]/den[1],num[1]/den[0]
def show(a):
 with localcontext() as c:
  c.prec=24
  return [str(D(r.numerator)/D(r.denominator)) for r in a]
for beta in (8,48):
 a=ratio(bessel(5,beta),bessel(1,beta))
 assert a[1]-a[0]<Q(1,10**50)
 assert 0<a[0]<=a[1]<1
 print('actual central Wilson multiplier spin2 beta',beta,show(a),'Dirichlet eigenvalue',show((1-a[1],1-a[0])))
 if beta==8: assert Q('.09')<a[0]<a[1]<Q('.25')
 else: assert Q('.776')<a[0]<a[1]<Q('.778')
T=[Q(1),Q(1,2)]; Z=sum(t**6 for t in T)
K=[[0,1],[1,0]]; B=[[0,1],[-1,0]]
def cross(A,B):
 return sum(T[i]*T[j]*(T[j]-T[i])*A[i][j]*B[j][i] for i in range(2) for j in range(2))/Z
def seminorm2(A):
 return sum(T[i]*T[j]*abs(T[j]-T[i])*A[i][j]**2 for i in range(2) for j in range(2))/Z
s=seminorm2(K);assert s==seminorm2(B) and cross(K,B)==s
minus=[[-x for x in r]for r in B];assert cross(K,minus)==-s and seminorm2(minus)==s
assert cross(K,K)==0 and seminorm2(K)>0
print('positive exact AP trace Z',Z,'opposite defect crosses',s,-s)
# Validated T4 transport intervals from E07_LINK_MODE_REVERSAL, not a re-run.
rat=ratio(bessel(5,48),bessel(1,48))
# Chebyshev mu4/w = (I4 - (I6+I2)/2)/(I0-I2)
aa,bb,cc,dd=bessel(4,48),bessel(6,48),bessel(2,48),bessel(0,48)
m4=ratio((aa[0]-(bb[1]+cc[1])/2,aa[1]-(bb[0]+cc[0])/2),(dd[0]-cc[1],dd[1]-cc[0]))
factor=(5*(1-rat[1])/(2*(1-m4[0])),5*(1-rat[0])/(2*(1-m4[1])))
for tag,l,h in (("singleton","9.47330e-11","2.693651e-10"),("triple","-1.786358e-10","-4.00365e-12")):
 lo,hi=map(Q,(l,h)); v=[r*s for r in (lo,hi)for s in factor]
 assert min(v)*max(v)>0
 print(tag,'actual spin2 increment via genuine character decomposition',show((min(v),max(v))))
