from fractions import Fraction as Q
from itertools import permutations,product
from math import prod
# Gaussian integer matrix entries (pairs of ints); keep unnormalized
# Clifford swap factors and divide conjugation by exactly 2^number.
def gi(a=0,b=0):return (a,b)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cz(a):return (a[0],-a[1])
def zsum(a):
 r=(0,0)
 for x in a:r=add(r,x)
 return r
def mat(x):return tuple(tuple(gi(v) if isinstance(v,int) else v for v in r) for r in x)
def mm(a,b):return tuple(tuple(zsum(mul(a[i][k],b[k][j]) for k in range(4)) for j in range(4)) for i in range(4))
def adj(a):return tuple(tuple(cz(a[j][i]) for j in range(4)) for i in range(4))
def star(a):return tuple(tuple(cz(x) for x in row) for row in a)
def scale(a,s):return tuple(tuple((x[0]*s,x[1]*s) for x in r) for r in a)
def sub(a,b):return tuple(tuple(add(x,neg(y)) for x,y in zip(r,q)) for r,q in zip(a,b))
i=gi(0,1);mi=gi(0,-1)
# Literal Paper.Step02 gamma and gammaFive, Paper.Symmetry.realForm.
G=[mat([[0,0,0,mi],[0,0,mi,0],[0,i,0,0],[i,0,0,0]]),
   mat([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   mat([[0,0,mi,0],[0,0,0,i],[i,0,0,0],[0,mi,0,0]]),
   mat([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
g5=mat([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]])
J=mat([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
I=mat([[int(i==j) for j in range(4)]for i in range(4)])
for g in G:assert mm(g,g)==I and mm(J,star(g))==mm(g,J)
n=0
for p in permutations(range(4)):
 f=list(range(4));P=I;m=0
 for k in range(4):
  j=f.index(p[k]);f[k],f[j]=f[j],f[k]
  if j!=k:P=mm(P,mm(g5,sub(G[k],G[j])));m+=1
 assert tuple(f)==p
 psgn=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
 for signs in product((-1,1),repeat=4):
  U=P
  for j,s in enumerate(signs):
   if s<0:U=mm(U,mm(g5,G[j]))
  assert mm(U,adj(U))==scale(I,2**m)
  for j,s in enumerate(signs):
   assert mm(mm(U,G[j]),adj(U))==scale(G[p[j]],s*2**m)
  det=psgn*prod(signs)
  assert mm(mm(U,g5),adj(U))==scale(g5,det*2**m)
  assert mm(J,star(U))==mm(U,J)
  # actual signed coordinate map, positive stored predecessor,
  # and signed endpoint lift for periodic gauge geometry.
  for N in (3,4):
   t=(1,2,0,1);x=(N-1,0,1,2)
   def H(x):
    y=list(t)
    for j in range(4):y[p[j]]=(t[p[j]]+signs[j]*x[j])%N
    return tuple(y)
   def Hinv(y):return tuple(signs[j]*(y[p[j]]-t[p[j]])%N for j in range(4))
   assert Hinv(H(x))==tuple(q%N for q in x)
   for j,s in enumerate(signs):
    y=list(x);y[j]=(y[j]+1)%N
    hx=H(x);hy=H(y)
    lo=list(hx)
    if s<0:lo[p[j]]=(lo[p[j]]-1)%N
    hi=list(lo);hi[p[j]]=(hi[p[j]]+1)%N
    assert (tuple(lo),tuple(hi))==((hx,hy) if s>0 else (hy,hx))
    n+=1
# Actual normalized Pauli adjoint basis invariants.
def d(a,b):return Q(a==b)
def eps(a,b,c):
 if len({a,b,c})<3:return Q(0)
 return Q((-1)**sum(x>y for i,x in enumerate((a,b,c)) for y in (a,b,c)[i+1:]))
def P4(i,x):
 a,b,c,e=x
 return (d(a,b)*d(c,e),d(a,c)*d(b,e),d(a,e)*d(b,c))[i]
X3=list(product(range(3),repeat=3));X4=list(product(range(3),repeat=4))
assert sum(eps(*x)**2 for x in X3)==6
Gram=[[sum(P4(i,x)*P4(j,x) for x in X4) for j in range(3)]for i in range(3)]
Inv=[[Q(i==j,6)-Q(1,30) for j in range(3)]for i in range(3)]
assert [[sum(Gram[i][k]*Inv[k][j] for k in range(3)) for j in range(3)]for i in range(3)]==[[Q(i==j)for j in range(3)]for i in range(3)]
# Project from arbitrary ordered tensor, ensure idempotence and
# exact invariance under a non-signed-permutation SO3 rotation.
def p3(T):return {x:eps(*x)*sum(eps(*y)*T[y] for y in X3)/6 for x in X3}
def p4(T):return {x:sum(P4(i,x)*Inv[i][j]*sum(P4(j,y)*T[y] for y in X4) for i in range(3) for j in range(3)) for x in X4}
R=[[Q(3,5),-Q(4,5),0],[Q(4,5),Q(3,5),0],[0,0,1]]
for X,proj in [(X3,p3),(X4,p4)]:
 for offset in range(6):
  T={x:Q((j*17+offset*7)%11-5,3) for j,x in enumerate(X)}
  S=proj(T);assert proj(S)==S
  for x in X:
   assert sum(prod(R[a][b] for a,b in zip(x,y))*S[y] for y in X)==S[x]
   n+=1
print("PASS",n,"exact physical gamma, signed spatial and Haar tensor checks")
