from fractions import Fraction as Q
from math import factorial
N,K=144,110
def series(x,n=None,l=180):
 a=Q(1) if n is None else (x/2)**n/factorial(n)
 s=a
 for j in range(1,l+1):
  a*=x/j if n is None else x*x/(4*j*(j+n)); s+=a
 r=x/(l+1) if n is None else x*x/(4*(l+1)*(l+n+1))
 rn=x/(l+2) if n is None else x*x/(4*(l+2)*(l+n+2))
 return s,s+a*r/(1-rn)
# sqrt3/pi bounds certified via square and Machin arctan alternating series.
def atan(q,l=100):
 s=sum((-1)**k*q**(2*k+1)/(2*k+1)for k in range(l))
 return s,s+q**(2*l+1)/(2*l+1)
a,b=atan(Q(1,5));c,d=atan(Q(1,239));pi=(16*a-4*d,16*b-4*c)
u,v=Q('1.73205080756887729352744634150587236694'),Q('1.73205080756887729352744634150587236695')
assert u*u<3<v*v
r=(u/pi[1],v/pi[0])
def j(m):
 if not m:return Q(2,3),Q(0)
 return Q(0),Q(-(0,1,1,0,-1,-1)[m%6],2*m)
def J(seq,k):
 return seq[abs(k)]
x=[j(m)for m in range(N+K+4)]
tot=[[Q(0),Q(0)]for _ in range(N+1)]
tk=Q(1)
for k in range(K+1):
 for n in range(N+1):
  for p in range(2):tot[n][p]+=tk*(x[n][p]-x[n+2][p])
 x=[tuple((J(x,i+1)[p]+J(x,i-1)[p])/2 for p in range(2))for i in range(len(x)-1)]
 tk*=Q(8,k+1)
# normalized old Wilson: divide shifted mass; cancels exp(-8).
b0=series(Q(8),1); mw=(b0[0]/4,b0[1]/4)
rem=2*tk/(1-Q(8,K+2))
neg=[]; widths=[]; bins={}
for n,(a,b) in enumerate(tot):
 i=[(a+b*z+e)/(n+1)/m for z in r for e in (-rem,rem)for m in mw]
 lo,hi=min(i),max(i);assert lo*hi>0
 if hi<0:neg.append(n);bins[n]=(-hi,-lo)
 widths.append(hi-lo)
assert max(widths)<Q(1,10**34)
print('verified repair-negative retained bins',len(neg),neg)
for n in (2,3,4):
 old=series(Q(8),n+1)
 C=bins[n];rr=(C[0]*b0[0]/old[1],C[1]*b0[1]/old[0])
 print('native low marked bin',n,'normalized positive repair coefficient',float(C[0]),'relative-to-original ratio',float(rr[0]))
pc=4*Q(1,10**26)*(N+1)**4*2095*216*4*74
assert pc<Q('2.4e-9')
print('raw spatial spin all error at absolute spectral coefficient cap 1e-26:',float(pc))
