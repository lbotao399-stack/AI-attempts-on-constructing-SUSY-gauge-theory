#!/usr/bin/env python3
"""Exact symbolic Gaussian/Berezin mixed squarefree marked contacts."""
from fractions import Fraction as F
from collections import defaultdict
from random import Random
from functools import lru_cache
from math import factorial
rng=Random(1432215)
# key odd exterior mask, commuting squarefree mask, z exponents
Z=(0,0,0,0)
def c(x):return {Z:F(x)} if x else {}
def odd(i):return {(1<<i,0,0,0):F(1)}
def even(i):return {(0,1<<i,0,0):F(1)}
def z(i):return {(0,0,1-i,i):F(1)}
def add(*ps):
 o=defaultdict(F)
 for p in ps:
  for k,v in p.items():o[k]+=v
 return {k:v for k,v in o.items() if v}
def sc(p,x):return {k:v*x for k,v in p.items() if v*x}
def mul(p,q):
 o=defaultdict(F)
 for (a,s,i,j),x in p.items():
  for (b,t,k,l),y in q.items():
   if a&b or s&t:continue
   sg=(-1)**sum((b&((1<<u)-1)).bit_count() for u in range(a.bit_length()) if a>>u&1)
   o[a|b,s|t,i+k,j+l]+=sg*x*y
 return {k:v for k,v in o.items() if v}
def prod(*ps):
 o=c(1)
 for p in ps:o=mul(o,p)
 return o
def exp(p):
 o=c(1);t=c(1)
 for n in range(1,20):
  t=mul(t,p)
  if not t:return o
  o=add(o,sc(t,F(1,factorial(n))))
 raise AssertionError('non-terminating')
def scoef(p,mask):return {(a,0,i,j):v for (a,s,i,j),v in p.items() if s==mask}
def oc(p,mask):return {(a^mask,s,i,j):v for (a,s,i,j),v in p.items() if a&mask==mask}
# Both b coefficients even original ζ*λ, s marks even distinct, real
# held payoff W is not translated in the completion; test arbitrary
# polynomial payoffs as exact finite algebra controls.
gauss=0
for _ in range(100):
 a=F(rng.randrange(1,5));d=F(rng.randrange(1,5));e=F(rng.randrange(-2,3),3);C=((a,e),(e,d));assert a*d>e*e
 @lru_cache(None)
 def mom(i,j):
  if i<0 or j<0:return F(0)
  if i+j==0:return F(1)
  if i:return (i-1)*C[0][0]*mom(i-2,j)+j*C[0][1]*mom(i-1,j-1)
  return (j-1)*C[1][1]*mom(0,j-2)
 def E(p):
  return add(*({(a,s,0,0):v*mom(i,j)} for (a,s,i,j),v in p.items()))
 b=[add(sc(mul(odd(0),odd(2)),F(rng.randrange(-2,3),3)),sc(mul(odd(1),odd(3)),F(rng.randrange(-2,3),3))) for i in range(2)]
 L=[[F(rng.randrange(-3,4),3)for i in range(2)]for j in range(2)];m=[F(rng.randrange(-2,3),2) for i in range(2)]
 s=[even(0),even(1)];v=[add(*(sc(s[j],L[j][i]) for j in range(2)))for i in range(2)]
 def variance(B):return add(*(sc(mul(B[i],B[j]),C[i][j]/2) for i in range(2) for j in range(2)))
 def lin(B):return add(*(mul(B[i],z(i)) for i in range(2)))
 def P(B):return exp(add(lin(B),sc(variance(B),-1)))
 X=[add(c(m[j]),*(sc(z(i),L[j][i])for i in range(2)))for j in range(2)]
 W=add(c(1),prod(z(0),z(1)),sc(z(0),rng.randrange(-2,3)),mul(mul(odd(4),odd(5)),z(1)),sc(mul(s[0],z(0)),2))
 B=[add(b[i],v[i])for i in range(2)]
 lhs=E(prod(P(b),exp(add(*(mul(s[j],X[j])for j in range(2)))),W))
 ref=exp(add(*(sc(s[j],m[j])for j in range(2)),variance(B),sc(variance(b),-1)))
 rhs=mul(ref,E(mul(P(B),W)));assert lhs==rhs;gauss+=1

refcases=0
for _ in range(160):
 # odd ζ bits0,1, canonical other bits2,3; λ bits4,5, insertion σ bits6,7
 a=F(rng.randrange(1,5));d=sc(mul(odd(0),odd(1)),F(rng.randrange(-3,4),5))
 j=[add(sc(odd(0),rng.randrange(-2,3)),sc(odd(2),rng.randrange(-2,3))),add(sc(odd(1),rng.randrange(-2,3)),sc(odd(3),rng.randrange(-2,3)))]
 ell=[[sc(odd(i),F(rng.randrange(-3,4),4))for i in range(2)] for k in range(2)]
 m=[F(rng.randrange(-3,4),4)for i in range(2)];k=F(rng.randrange(-2,3),3);s=[even(0),even(1)]
 js=[add(j[i],*(mul(s[t],ell[t][i])for t in range(2)))for i in range(2)]
 # G=[[0,-1/(a+d)],[1/(a+d),0]]
 gi=add(c(-1/a),sc(d,1/(a*a)));G=[[{},gi],[sc(gi,-1),{}]]
 def bil(u,v):return add(*(prod(u[i],G[i][j],v[j])for i in range(2)for j in range(2)))
 refexp=add(sc(s[0],m[0]),sc(s[1],m[1]),sc(mul(s[0],s[1]),k))
 pf=add(c(1),sc(d,1/a));R0=mul(pf,exp(sc(bil(j,j),F(-1,2))))
 R=prod(exp(refexp),pf,exp(sc(bil(js,js),F(-1,2))))
 lam=[odd(4),odd(5)];action=sc(prod(add(c(a),d),*lam),-1)
 direct=sc(oc(exp(add(action,refexp,*(mul(js[i],lam[i])for i in range(2)))),48),-1/a)
 assert R==direct
 U=[add(c(m[t]),sc(bil(ell[t],j),-1))for t in range(2)];V=add(c(k),sc(bil(ell[0],ell[1]),-1))
 assert scoef(R,3)==mul(R0,add(mul(*U),V))
 W0=add(c(1),mul(odd(2),odd(3)));W1=add(c(2),mul(odd(0),odd(1)));W2=c(-1);W12=add(c(3),mul(odd(0),odd(2)))
 W=add(W0,mul(s[0],W1),mul(s[1],W2),prod(*s,W12))
 assert scoef(mul(R,W),3)==mul(R0,add(prod(add(mul(*U),V),W0),mul(U[0],W2),mul(U[1],W1),W12))
 # Independent odd insertion sign under original ordered λ Wick integral.
 sigma=[odd(6),odd(7)];jins=[add(j[i],sigma[i])for i in range(2)]
 Rins=mul(pf,exp(sc(bil(jins,jins),F(-1,2))))
 # σ at bits6,7 after preexisting source tags: even coefficient extraction
 # requires no extra sign when both moved together.
 ins=oc(Rins,192)
 directins=sc(oc(prod(exp(add(action,*(mul(j[i],lam[i])for i in range(2)))),*lam),48),-1/a)
 assert sc(ins,-1)==directins
 refcases+=1

for _ in range(1000):
 x0,y=[F(rng.randrange(-10,11),3)for i in range(2)];dx,dy=[F(rng.randrange(-4,5),7)for i in range(2)];x=x0+dx;y0=y-dy;E=max(abs(dx),abs(dy));P=max(abs(x0),abs(y));assert abs(x*y-x0*y0)<=2*P*E
print(f'PASS exact tilted marked Gaussian {gauss}, common mixed Wick/contact convolution and odd insertion {refcases}, product errors 1000')
