from fractions import Fraction as Q
from itertools import product
from math import factorial as f
import json
# Raw coefficients [s degree,k degree,theta degree]. Coefficients are Taylor, not derivatives.
ix=tuple(product(range(3),range(2),range(2))); m=(2,1,1); zero=(0,0,0)
C=lambda x:{zero:Q(x)}
def add(*P):
 return {i:sum(p.get(i,0) for p in P)for i in ix}
def sc(p,q):return {i:x*q for i,x in p.items()}
def mul(p,q):
 o={i:Q(0)for i in ix}
 for a,x in p.items():
  for b,y in q.items():
   z=tuple(i+j for i,j in zip(a,b))
   if z in o:o[z]+=x*y
 return o
def X(p): # no nonzero constant; nilpotence at order 5
 assert p.get(zero,0)==0
 a=C(1);r=C(1)
 for i in range(1,5):
  a=mul(a,p);r=add(r,sc(a,Q(1,f(i))))
 return r
def log(p):
 r=sc(p,1/p[zero]);r[zero]=Q(0);s={};a=C(1)
 for i in range(1,5):
  a=mul(a,r);s=add(s,sc(a,Q((-1)**(i+1),i)))
 return s
def pin(j,p=None):
 a,c,b,d,v=map(Q,j)
 D={(1,0,0):a,(2,0,0):c/2,(0,1,0):b,(1,1,0):d,(2,1,0):v/2}
 if p is not None:
  z,aa,cc,bb,dd,vv=map(Q,p)
  D.update({(0,0,1):z,(1,0,1):aa,(2,0,1):cc/2,(0,1,1):bb,(1,1,1):dd,(2,1,1):vv/2})
 return D
def dot(*a):return tuple(__import__('functools').reduce(lambda x,y:x*y,q,1)for q in zip(*a))
def ident(weights, raw, diff):
 E=lambda R:sum(x*y for x,y in zip(weights,R))
 Zs=[X(pin(T,P))for T,P in zip(raw,diff)]
 exact=2*log(add(*[sc(z,w)for z,w in zip(Zs,weights)]))[m]
 a,c,b,d,j=zip(*raw)
 A,Cc,B,D,J=[tuple(x-E(p) for x in p)for p in (a,c,b,d,j)]
 A2=dot(A,A); AB=dot(A,B)
 k0=[j0+c0*b0+2*a0*d0+a02*b0-E(A2)*b0-2*E(AB)*a0 for j0,c0,b0,a0,d0,a02 in zip(J,Cc,B,A,D,A2)]
 ks=[2*(d0+ab)for d0,ab in zip(D,AB)]
 kk=[c0+a02 for c0,a02 in zip(Cc,A2)]
 ks2=[2*a0 for a0 in A]
 def center(p):return [x-E(p)for x in p]
 projected=[center(p)for p in (k0,ks,B,kk,ks2)]+[[Q(1)]*len(a)]
 predicted=sum(E(dot(k,e))for k,e in zip(projected,zip(*diff)))
 assert exact==predicted, (exact,predicted)
 cost=sum((max(e)-min(e))*E(tuple(map(abs,k)))/2 for k,e in zip(projected,zip(*diff)) if k!=[Q(1)]*len(a))+max(map(abs,[d[-1]for d in diff]))
 assert abs(exact)<=cost
 # Common weight exact merging and signed covariance from log jets.
 aa,bb,cc=map(E,[a,b,c]); base=E(j)+E(dot(Cc,B))+2*E(dot(A,D))+E(dot(A2,B))
 val=2*log(add(*[sc(X(pin(T)),w)for T,w in zip(raw,weights)]))[(2,1,0)]
 assert base==val
 return dict(dJ_exact=str(exact),sharp_local_abs_bound=str(cost),common_mixed_exact=str(base))
W=[Q(1,5),Q(1,3),Q(7,15)]
old=[list(map(Q,p))for p in [(1,2,4,-3,5),(-2,3,-2,1,7),(0,-3,8,3,-4)]]
diff=[list(map(Q,p))for p in [(3,1,-2,5,7,0),(2,2,-3,1,0,4),(0,-4,2,5,3,-3)]]
r1=ident(W,old,diff)
r2=ident(W,old,[[z,0,0,t,0,0]for z,s,u,t,m,n in diff])
# Common kss is not the weighted mean of constituent kss, even if each is zero.
R=ident([Q(1,2)]*2, [[0,1,1,0,0],[0,-1,-1,0,0]], [[Q(0)]*6]*2)
assert R['common_mixed_exact']=='1'
print(json.dumps(dict(general_signed=r1,source_free=r2,independent_normalized_sign_counterexample=R,proof_style='exact rational raw Taylor polynomial; checked identity preserving moving normalization'),indent=2))
