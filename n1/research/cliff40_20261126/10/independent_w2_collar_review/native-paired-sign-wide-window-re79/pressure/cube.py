from check import F,mg,ln,Clo,newp8
from math import factorial
from itertools import product
import json
N=18
def shift(x,i):
 y=list(x); y[i]=(y[i]+1)%N; return tuple(y)
def edge_nodes(a,j):
 return [a,shift(a,j)]
def cube(a):
 edges={}
 for j in range(3):
  k,l=(i for i in range(3) if i!=j)
  for b,c in product((0,1),repeat=2):
   v=a
   if b:v=shift(v,k)
   if c:v=shift(v,l)
   edges[v,j]=1
 return edges
from collections import Counter
counts=Counter(q for a in product(range(N),repeat=3) for q in cube(a))
assert len(counts)==3*N**3 and set(counts.values())=={4}
def char(L):
 a,b=[F(0)],[F(1)]
 for _ in range(L):
  yield b
  A=[F(0)]+[2*x for x in b]
  for j,x in enumerate(a):A[j]-=x
  a,b=b,A
def series(s,twice=1):
 f=[2*s*twice,F(16)*twice,-8*s*twice]
 t=[F(1)]; z=[F(0)]*(385); J=192
 for n in range(J+1):
  for j,a in enumerate(t):z[j]+=a
  c=[F(0)]*(len(t)+2)
  for j,a in enumerate(t):
   for x,b in enumerate(f):c[j+x]+=a*b/(n+1)
  t=c
 b=(F(16)+10*s)*twice
 r=b**(J+1)/factorial(J+1)/(1-b/(J+2))
 return z,r
def raw(z,q):
 return sum(x*sum(y*mg(j+i) for i,y in enumerate(z)) for j,x in enumerate(q))
def cert(s):
 z,r=series(s)
 zz,rr=series(s,2)
 c=raw(z,[1])
 upper=F(1)
 L=12
 for l,q in enumerate(char(L+1)):
  if l==0:continue
  # |chi_l(x)| <= l+1 on S^3.
  U=(abs(raw(z,q))+r*(l+1))/((l+1)*(c-r))
  U=F((U*10**24).__ceil__(),10**24)
  upper+=(l+1)**2*U**6
 # Parseval bounds the sum of squares of raw Fourier coefficients.
 # d^2 * a^6 <= d^-4 * |raw coefficient/c0|^6.
 M=(raw(zz,[1])+rr)/(c-r)**2
 # d starts L+2; sum d^-4 <= 1/[3(L+1)^3]
 upper+=M**3/(3*(L+1)**3)
 # Compute lower counterpart, useful to report finite cube correction.
 auxiliary=(6*ln(c+r)[1]+ln(upper)[1])/12
 return auxiliary,upper
s=F(25,16)
paux,norm=cert(s)
chi=(newp8+Clo-paux)/s
B=(12+F(3,1259712))*(3-chi)/4
print(json.dumps(dict(s=str(s),cube_factor_upper=float(norm),native_cube_aux_pressure_upper=float(paux),chi2_lower=float(chi),B_upper=float(B),native_variable_link_multiplicity=4),indent=2))
from itertools import combinations
pfaces=Counter((a if side==0 else shift(a,k),i,j)
 for a in product(range(N),repeat=3) for i,j in combinations(range(3),2)
 for k in range(3) if k not in (i,j) for side in (0,1))
assert len(pfaces)==3*N**3 and set(pfaces.values())=={2}
assert paux<F('3.395633778') and chi>F('.7314481738') and B<F('6.805656830')
