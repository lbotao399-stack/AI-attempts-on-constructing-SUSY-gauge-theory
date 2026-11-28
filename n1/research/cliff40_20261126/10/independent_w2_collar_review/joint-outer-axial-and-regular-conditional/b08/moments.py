"""Exact S^3 weak-band moments after temporal holonomy axis is rotated to x."""
from free import *
from itertools import product
from math import isqrt,prod
@lru_cache(None)
def radial(p,j,inside):
 z=P(0)
 for q in range(j+1):
  v=weak(p+2*q) if inside else P(haarMoment(p+2*q))
  z=plus(z,sc(v,(-1)**q*comb(j,q)))
 return z
def dm(a,al,j):
 d=sum(al);aa=sum(x*x for x in a)
 z=F(0)
 for be in product(*(range(x//2+1) for x in al)):
  k=d-sum(be)
  if k>j:continue
  r=tuple(x-2*y for x,y in zip(al,be))
  w=F(comb(j,k)*factorial(k),prod(factorial(x) for x in (*be,*r)))
  z+=w*aa**(j-k)*prod((2*x)**q for x,q in zip(a,r))
 return z*prod(factorial(x) for x in al)
def moment(poly,ax,inside,J=72):
 ax=tuple(map(F,ax)); L=sum(q*q for q in ax)
 assert L<=48**2
 k=isqrt(L.numerator//L.denominator)
 if k*k<L:k+=1
 if J+2<=k: raise ValueError("short Taylor truncation")
 error=sum(abs(F(v)) for v in poly.values())*F(k**(J+1),factorial(J+1))/(1-F(k,J+2))
 ans=P(0)
 for (p,*al),v in poly.items():
  d=sum(al)
  for j in range((d+1)//2,(J+d)//2+1):
   A=F(v)*dm(ax[1:],al,j)/factorial(2*j+1)
   if not A:continue
   for b in range(J-2*j+d+1):
    if (p+b)%2:continue
    ans=plus(ans,sc(radial(p+b,j,inside),A*ax[0]**b/factorial(b)))
 return ans[0]-error,ans[1]+error
if __name__=='__main__':
 V={(0,0,0,0):F(1),(2,0,0,0):F(2),(0,2,0,0):F(3)}
 assert moment(V,(0,0,0,0),False)==P(F(9,4))
 # Actual native ALL-PF conditional above: independently re-integrate rounded α with a directed interval.
 p=F('-0.06037031161376321')
 assert max(abs(p-x) for x in alpha)<F(1,10**16)
 denom,Zer=moment({(0,0,0,0):(1+p)**2,(2,0,0,0):-2*p*(1+p),(4,0,0,0):p*p},(48,0,0,0),True,196)
 assert denom<=Zer and abs(denom-num[0])<F(1,10**14)
 print("generic signed S3 moment engine: finite exact coordinate recursions, actual normalizer calibration only, no ambient integration")
