from fractions import Fraction as Q
from itertools import product
I=((1,0,0),(0,1,0),(0,0,1))
O=((0,0,0),)*3
A=((0,0,0),(0,0,-2),(0,2,0))
B=((0,0,2),(0,0,0),(-2,0,0))
def matmul(a,b):
 return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def add(a,b):
 return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))
def neg(a):
 return tuple(tuple(-x for x in row) for row in a)
def jetsmul(a,b):
 # square-free two-variable coefficients 1,x,y,xy.
 pairs=((0,0),(1,0),(0,1),(1,1))
 out=[]
 for p in pairs:
  v=O
  for i,j in product(range(4),repeat=2):
   if tuple(x+y for x,y in zip(pairs[i],pairs[j]))==p:
    v=add(v,matmul(a[i],b[j]))
  out.append(v)
 return tuple(out)
forward=jetsmul((I,O,B,O),(I,A,O,O))
reverse=jetsmul((I,neg(A),O,O),(I,O,neg(B),O))
assert forward[3]==matmul(B,A) and reverse[3]==matmul(A,B)
assert forward[3]!=reverse[3]
assert jetsmul(forward,reverse)==(I,O,O,O)
s0=Q(1,32)
P={0:Q(2),1:Q(3)}
R={0:Q(4),2:Q(5)}
diag=4*sum(P[e]*R[e] for e in P.keys() & R.keys())/s0**2
allpairs=4*sum(P.values())*sum(R.values())/s0**2
assert diag==32768 and allpairs==184320
# Exact radius budget: same-link sum vs separate-link max.
r1,r2=s0/(2*P[0]),s0/(2*R[0])
assert r1*P[0]+r2*R[0]==s0 and 1/(r1*r2)==diag
u1,u2=s0/P[1],s0/R[2]
assert max(u1*P[1],u2*R[2])==s0
assert 1/(u1*u2)==15360
print('noncommuting forward/reverse contact preserved; inverse-pair jet cancellation exact')
print('same-link',diag,'all-pairs overcharge',allpairs,'distinct-link',1/(u1*u2))
