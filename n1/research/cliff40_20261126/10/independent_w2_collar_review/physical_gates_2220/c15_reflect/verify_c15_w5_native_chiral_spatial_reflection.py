from fractions import Fraction as F
from itertools import permutations
def matmul(A,B):return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)
def tr(A):return tuple(zip(*A))
def scale(x,A):return tuple(tuple(x*a for a in r) for r in A)
def dag(A):return tuple(tuple(x.conjugate() for x in r) for r in zip(*A))
def diag(*a):return tuple(tuple(x if i==j else 0 for j in range(len(a))) for i,x in enumerate(a))
# Literal Ward source gamma basis uses Gaussian integers here.
p=(((0,1),(1,0)),((0,-1j),(1j,0)),((1,0),(0,-1)))
G=[diag(1,1,-1,-1)]
for P in p:
  G.append(tuple(tuple((1j*P[i][j-2] if i<2<=j else -1j*P[i-2][j] if j<2<=i else 0) for j in range(4)) for i in range(4)))
g5=matmul(matmul(G[0],G[1]),matmul(G[2],G[3]))
S=scale(1j,matmul(g5,G[2]))
assert matmul(S,dag(S))==diag(1,1,1,1)
for i,gi in enumerate(G):
  assert matmul(S,matmul(gi,dag(S)))==scale(-1 if i==2 else 1,gi)
def det3(M):
 return sum((-1)**sum(o[i]>o[j] for i in range(3) for j in range(i+1,3))*M[0][o[0]]*M[1][o[1]]*M[2][o[2]] for o in permutations(range(3)))
def mirror(n,e):
  x,i=e;x=list(x);x[2]=(-x[2]-int(i==2))%n
  return tuple(x),i
for n in (2,3,4,16):
  rows=[((0,0,j,0),2) for j in range(n)]
  assert all(mirror(n,mirror(n,e))==e for e in rows)
  assert sum(mirror(n,e)==e for e in rows)==int(n%2==1)
u=F(4,5)
# Genuine pure gauge at fixed V=I: g at origin=I, choose three adjacent g with these imaginary vectors.
v=((u,0,0),(0,u,0),(0,0,u));vp=(v[0],tuple(-x for x in v[1]),v[2])
assert det3(v)==F(64,125) and det3(vp)==-det3(v)
assert det3(v)*det3(v)==det3(vp)*det3(vp) # physically reflected directions undo the chirality sign
print("native pure-gauge determinant +/-64/125; reflected spatial orbit cancels only unsigned-even weighted sum")
