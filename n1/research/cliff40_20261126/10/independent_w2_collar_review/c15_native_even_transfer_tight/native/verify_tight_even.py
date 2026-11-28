from fractions import Fraction as F
from itertools import combinations
from math import factorial

# All exact inequalities at z=log 2<.694.
x=F(347,1000)
a=x**4/4
tail=(x**8/factorial(4)**2)/(1-x**4/(5*6)**2)
assert tail<F(365,10**9)
# Root angular observable after azimuthal average has degree at most 4.
# 4-node GL is positive degree-7 exact. Largest node squared <.742.
glsq=F(742,1000)
assert ((35*glsq-15)/2)**2>30 and 35*glsq>15
qmax=(4*glsq-1)/3
assert qmax==F(82,125)
low=(1-a/3-tail)**2
high=(1+qmax*a+tail)*(1+a/9+tail)
sign=high/low
assert sign<F(100522,100000)
print('exact whole-measure sufficient sign margin < %.12g < 1.00522'%float(sign))
print('unnormalized lower %.12g, upper %.12g (common positive D)'%(float(low),float(high)))

# Native exact spin structure (Gaussian integers).
I=((1,0),(0,1)); X=((0,1),(1,0)); Y=((0,-1j),(1j,0)); Z=((1,0),(0,-1))
def kr(a,b):
 return tuple(tuple(a[i//2][j//2]*b[i%2][j%2] for j in range(4)) for i in range(4))
def tr(a):return tuple(zip(*a))
def mt(a,b):return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in tr(b)) for row in a)
g=(kr(X,X),kr(X,Y),kr(X,Z),kr(Y,I))
C=mt(g[0],g[2])
terms={}
for k in range(5):
 for ids in combinations(range(4),k):
  W=kr(I,I)
  for i in ids:W=mt(W,g[i])
  c=mt(C,W); p=(c[0][2],c[0][3])
  if any(p): terms[ids]=tuple(-v for v in p)
assert terms=={(0,):(1,0),(1,):(1j,0),(2,):(0,-1),(3,):(0,-1j),
  (0,1,2):(0,1j),(0,1,3):(0,-1),(0,2,3):(-1j,0),(1,2,3):(1,0)}
for n in (1,3):
 transpose_sign=(-1)**(n*(n+1)//2)
 assert transpose_sign==(-1 if n==1 else 1)
print('native odd A02/A03 exactly collects 4 antisymmetric vector blocks and 4 symmetric axial blocks')

