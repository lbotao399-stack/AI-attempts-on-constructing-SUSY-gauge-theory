from fractions import Fraction as F
from itertools import product

d=64
u,v=F(3,5),F(4,5)
vac,tri=0,7
def add(*xs):
 y={}
 for x in xs:
  for k,a in x.items(): y[k]=y.get(k,0)+a
 return {k:a for k,a in y.items() if a}
def scale(a,w): return {i:a*b for i,b in w.items() if a*b}
def op(j,dag,w):
 return {i^(1<<j):a*(-1)**((i&((1<<j)-1)).bit_count()) for i,a in w.items()
         if bool(i&(1<<j)) != dag}
def bare(color,flav,dag,w):
 # a=u alpha+v beta^dagger; b=u beta-v alpha^dagger
 return add(scale(u,op(color+3*flav,dag,w)),
            scale(v*(-1)**flav,op(color+3*(1-flav),not dag,w)))
def H(w):
 return add(scale(6,w),*(scale(-1,bare(c,f,True,bare(c,f,False,w)))
                         for c,f in product(range(3),range(2))))
def A(w):
 # Self-adjoint cubic i times real product; strip common i for exact test.
 for c in (2,1,0):
  w=add(bare(c,0,False,w),bare(c,0,True,w))
 return w
E={vac,tri}
checks=0
def pairgen(i,j,w):
 return add(*(add(op(i+3*f,True,op(j+3*f,False,w)),
                  scale(-1,op(j+3*f,True,op(i+3*f,False,w)))) for f in (0,1)))
p0={vac:1}
for i,j in ((0,1),(0,2),(1,2)):
 for w0 in (p0,{tri:1},H(p0),A(p0),A({tri:1})):
  assert pairgen(i,j,w0)=={}
  checks+=1
assert H({tri:1})=={tri:3}
checks+=1
for N in (4,6,8,12,20,32,64):
 def eigen(i):
  return (1-F(1,N))**((i&7).bit_count()) * F(1,2)**((i>>3).bit_count())
 def B(w): 
  out=[]
  for q,g in w.items():
   for p,h in H({q:1}).items():
    if (p in E)==(q in E) or not ((p>>3) or (q>>3)):continue
    out.append({p:g*h*(eigen(p)+eigen(q))/(2*(eigen(p)-eigen(q)))})
  return add(*out)
 p0={vac:1}
 z=(1-F(1,N))/2
 expected=6*u**3*v**2*(1+z)/(2*(1-z))
 assert H(p0)=={0:6*u*u,9:-2*u*v,18:-2*u*v,36:-2*u*v}
 assert A(p0)[tri]==u**3
 assert B(A(p0)).get(tri,0)==0
 assert A(B(p0)).get(tri,0)==-expected
 assert add(B(A(p0)),scale(-1,A(B(p0))))[tri]==expected
 assert add(B(A({tri:1})),scale(-1,A(B({tri:1}))))[vac]==-expected
 checks+=6
 for a in range(N+1):
  b=N-a
  paired=expected*(eigen(tri)**a+eigen(tri)**b)
  assert paired>=2*expected*F(3,4)**12
  checks+=1
print(f"PASS: {checks} exact singlet bare-hole and virtual contact checks")
