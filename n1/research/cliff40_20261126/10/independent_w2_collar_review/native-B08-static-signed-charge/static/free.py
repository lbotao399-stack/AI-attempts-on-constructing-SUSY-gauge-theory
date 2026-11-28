from fractions import Fraction as F
from math import factorial,comb
from itertools import combinations_with_replacement
from collections import Counter
import json
N=18; m=F(-1,1259712); h=F(1,64)
def P(x):return (F(x),F(x))
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def sc(a,c):return min(c*a[0],c*a[1]),max(c*a[0],c*a[1])
def sub(a,b):return plus(a,sc(b,-1))
def mul(a,b):
 x=[u*v for u in a for v in b];return min(x),max(x)
def sq(a):return (0 if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2))
def div(a,b):
 assert b[0]>0
 return mul(a,(1/b[1],1/b[0]))
def quant(a,bits=75):
 D=2**bits;return F((a[0]*D).__floor__(),D),F((a[1]*D).__ceil__(),D)
def at(d,J=32):
 x=F(1,d);a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(J+1));return a-x**(2*J+3)/(2*J+3),a
pi=plus(sc(at(5),16),sc(at(239),-4))
def C(j):
 if j==0:return P(1)
 if j==N:return P(-1)
 x=(pi[0]+pi[1])*j/(2*N);err=(pi[1]-pi[0])*j/(2*N)
 p=sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(33))
 e=x**66/factorial(66)
 return quant((p-e-err,p+err))
arr=[C(j) for j in range(19)]
def bins(j):return min(j%(2*N),2*N-(j%(2*N)))
time=Counter(bins(2*k+1) for k in range(N)); sp=Counter(bins(2*k) for k in range(N))
kappa=P(0); bulk=0
for it,ct in time.items():
 t=arr[it]; s0=sub(P(1),sq(t))
 for xyz in combinations_with_replacement(sp,3):
  mult=F(ct*sp[xyz[0]]*sp[xyz[1]]*sp[xyz[2]])
  for e in Counter(xyz).values():mult/=factorial(e)
  mult=int(6*mult); bulk+=mult
  A=sub(P(4+m),t); ss=s0
  for i in xyz:
   A=sub(A,arr[i]);ss=plus(ss,sub(P(1),sq(arr[i])))
  fr=div(sub(mul(A,t),s0),plus(sq(A),ss))
  kappa=plus(kappa,sc(quant(fr),mult))
assert bulk==N**4
kap=quant(sc(kappa,F(1,bulk)))
alpha=sc(mul(kap,plus(P(1),kap)),4)
assert 1+min(0,alpha[0])>F('.3')
def haarMoment(e):
 if e%2:return F(0)
 q=e//2
 return F(comb(2*q,q),4**q*(q+1))
from functools import lru_cache
@lru_cache(None)
def weak(e):
 if e%2:return P(0)
 H=48;coef=F(1);s=0
 for l in range(H+1):
  if l:coef*=F(2*l-3,2*l)  # (1-x²)^1/2 binomial signs
  s+=coef*h**(e+2*l+1)/(e+2*l+1)
 er=h**(e+2*H+3)/(1-h*h)
 return div((4*(s-er),4*(s+er)),pi)
J=196
def calc(j,inside):
  ans=P(0); t=F(1)
  for n in range(J+1):
   if n%2==0:
    mm=P(0)
    for k in range(j+1):
     term=weak(n+2*k) if inside else P(haarMoment(n+2*k))
     mm=plus(mm,sc(term,(-1)**k*comb(j,k)))
    ans=plus(ans,sc(mm,t))
   t*=F(48,n+1)
  err=t/(1-F(48,J+2))
  return ans[0]-err,ans[1]+err
def Z(inside):
 return plus(plus(calc(0,inside),sc(mul(alpha,calc(1,inside)),2)),mul(sq(alpha),calc(2,inside)))
num,den=Z(True),Z(False)
v=div(num,den)
assert 0<v[0]<v[1]<F(1,10**16) and v[1]-v[0]<F(1,10**35)
print(json.dumps(dict(N=N,m=str(m),fourier_modes_verified=bulk,seam_link_outward_pinned=False,selected_temporal_link='0->1 at spatial origin',native_temporal_weak_cutoff=str(h),six_identity_staples=True,kappa=list(map(float,kap)),pf_ratio_alpha=list(map(float,alpha)),normalizer_weak=list(map(float,num)),normalizer_all=list(map(float,den)),conditional_signed_probability=list(map(float,v)),enclosure_width_lt_1e_35=True,actual_ambient_probability=False),indent=2))
