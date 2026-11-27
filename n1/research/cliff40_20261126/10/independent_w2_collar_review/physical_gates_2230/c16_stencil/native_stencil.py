"""Exact 3x3 finite source stencil on pinned true one-link native conditional."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha256
from math import factorial,comb
import json,re
def I(x):x=Q(x);return x,x
def add(*L):return sum(x[0] for x in L),sum(x[1] for x in L)
def sc(A,c):return tuple(sorted([A[0]*c,A[1]*c]))
def sub(A,B):return add(A,sc(B,-1))
def mul(*L):
 from math import prod
 x=[prod(v) for v in product(*L)]
 return min(x),max(x)
def div(A,B):assert B[0]>0;return mul(A,(1/B[1],1/B[0]))
def rad(a,e):return a[0]-e,a[1]+e
def outer(a):
 n=10**13
 return [str(Q((a[0]*n).__floor__(),n)),str(Q((a[1]*n).__ceil__(),n))]
ROOT=Path(__file__).parent
def pin(f,h):
 b=(ROOT/f).read_bytes();assert sha256(b).hexdigest()==h
 return json.loads(b)
J=pin('centered.json','db5565470528fe6defde88f80becd360963e6d52da56d518d352298626c94da8')
g=Q(pin('projector.json','b2d254a2debe99f842e8e37273095867ffa52e17d458562aff1c5ee2643e9af2')['q_all_center_plus_derivative_per_penalty'])
m=re.fullmatch(r"(\d+)\*u\*\*2/(\d+) \+ (\d+)\*u/(\d+) \+ (\d+)/(\d+)",J['ratio_polynomial'])
n2,d2,n1,d1,n0,d0=map(int,m.groups())
C=(Q(n0,d0),Q(n1,d1),Q(n2,d2));assert all(x>0 for x in C) and sum(C)==1
def radial(k,u):
 assert 0<=u[0]<=u[1]<64
 def terms(x):
  a=sum((x**j/Q(4**(j+k)*factorial(j)*factorial(j+k+1)) for j in range(61)),Q())
  t=x**61/Q(4**(61+k)*factorial(61)*factorial(62+k))
  return a,a+t/(1-x/(4*62*(63+k)))
 return terms(u[0])[0],terms(u[1])[1]
def W(s,beta):
 c=sum((-1)**j*(s/2)**(2*j)/factorial(2*j) for j in range(7))
 z=sum((-1)**j*(s/2)**(2*j+1)/factorial(2*j+1) for j in range(7))
 u=rad(I(c),abs(s/2)**14/factorial(14))
 v=rad(I(z),abs(s/2)**15/factorial(15))
 x=sc(add(I(-6),u),beta); y=sc(v,beta)
 xx=mul(x,x)
 yy=(0 if y[0]<=0<=y[1] else min(y[0]**2,y[1]**2),max(y[0]**2,y[1]**2))
 R=add(xx,yy)
 f=[radial(k,R) for k in range(5)]
 d2=add(sc(f[1],2),sc(mul(xx,f[2]),4))
 d4=add(sc(f[2],12),sc(mul(xx,f[3]),48),sc(mul(xx,xx,f[4]),16))
 return add(sc(f[0],C[0]),sc(d2,C[1]),sc(d4,C[2]))
def M(n):
 k=n//2
 return Q(0) if n%2 else Q(comb(2*k,k),(k+1)*4**k)
def direct(k):
 # Positive-even density tilted by x=-5. Omitted series term <=|x|^81/81! geometric.
 out=sum(((-5)**j*sum((c*M(j+k+2*i) for i,c in enumerate(C)),Q())/factorial(j) for j in range(81)),Q())
 return rad(I(out),Q(5**81,factorial(81))/(1-Q(5,82)))
def main():
 h=Q(1,65536); r=Q(1,2);k=h/r; U=Q(3**12)
 A={(j,b):W(j*h,1+b*h) for j,b in product((-1,0,1),repeat=2)}
 ds=lambda b:sc(sub(A[1,b],A[-1,b]),1/(2*h))
 ss=lambda b:sc(add(A[1,b],A[-1,b],sc(A[0,b],-2)),1/h**2)
 db=lambda f:sc(sub(f(1),f(-1)),1/(2*h))
 one=lambda p:U/r**p*k*k/(1-k*k)
 two=lambda p:U/r**p*((1-k*k)**-2-1)
 Z=A[0,0]; S=rad(ds(0),one(1)); H=rad(ss(0),2*one(2))
 B=rad(db(lambda j:A[0,j]),one(1)); BS=rad(db(ds),two(2)); BH=rad(db(ss),2*two(3))
 v=[direct(j) for j in range(4)]
 jd=(v[0],I(0),sc(add(sc(v[1],-1),sc(sub(v[0],v[2]),Q(1,3))),Q(1,4)),
     sc(v[1],-5),I(0),sc(add(sc(v[1],-1),sc(sub(v[0],v[2]),Q(2,3)),sc(v[2],5),
                              sc(sub(v[1],v[3]),Q(-5,3))),Q(1,4)))
 names=('Z','Z_s','Z_ss','Z_beta','Z_beta_s','Z_beta_ss')
 arr=Z,S,H,B,BS,BH
 assert max(Z[0],jd[0][0])<=min(Z[1],jd[0][1])
 assert all(p[0]<=d[0]<=d[1]<=p[1] for p,d in zip(arr[1:],jd[1:]))
 proj=sc(add(sc(div(BH,Z),-1),div(mul(H,B),mul(Z,Z)),sc(div(mul(S,BS),mul(Z,Z)),2),
             sc(div(mul(S,S,B),mul(Z,Z,Z)),-2)),4*g)
 assert proj[0]>Q(17,100) and proj[1]<Q(1,5)
 print(json.dumps(dict(kind='pinned one-link only; no physical mixed 324-link claim', step=str(h),
  normalized_basis='all raw jets have same unnormalized native orbit partition; common scalar suppressed',
  jets={k:outer(v) for k,v in zip(names,arr)},direct_analytic_control_pass=True,
  even_first_derivative_exact_zero=True,projected_linked_slope_outward=outer(proj),
  independent_remainder_bound=dict(Z_s=str(one(1)),Z_ss=str(2*one(2)),Z_beta_s=str(two(2)),Z_beta_ss=str(2*two(3)))),indent=2))
if __name__=='__main__':main()
