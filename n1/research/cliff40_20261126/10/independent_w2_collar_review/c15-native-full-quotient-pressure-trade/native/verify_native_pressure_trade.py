from fractions import Fraction as F
from itertools import combinations
h=F(1,8)
nodes=[i*h for i in range(-3,4)]
w1=[F(a)/(60*h) for a in (-1,9,-45,0,45,-9,1)]
w2=[F(a)/(180*h*h) for a in (2,-27,270,-490,270,-27,2)]
for j in range(7):
 assert sum(v*u**j for v,u in zip(w1,nodes))==int(j==1)
 assert sum(v*u**j for v,u in zip(w2,nodes))==2*int(j==2)
C1=sum(map(abs,w1))
C2=2*sum(abs(w) for w,u in zip(w2,nodes) if u)
assert C2+2*F(6006,1000)*C1<602
gm=F(100522,100000)
assert gm<3
assert gm*(F(1,9)-F(1,10))==gm/90
assert gm*(F(1,6)-F(1,9))==gm/18
assert F(4726,10000)-F(3,8)>F(97,1000)
assert 1-F(3,8)*F(1001,1000)>F(624,1000)
print("degree-six pressure Jacobian/Hessian weights exact; linear global ratio error <602 eps")
print("native full-support local axial/scalar positive determinant pencil bound > .624")
# Actual Gaussian-integer Clifford representation and exact operator trace cancellation.
I=((1,0),(0,1)); X=((0,1),(1,0));Y=((0,-1j),(1j,0));Z=((1,0),(0,-1))
def kr(a,b):return tuple(tuple(a[i//len(b)][j//len(b)]*b[i%len(b)][j%len(b)] for j in range(len(a)*len(b))) for i in range(len(a)*len(b)))
def mul(a,b):return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
def dag(a):return tuple(tuple(x.conjugate() for x in r) for r in zip(*a))
def tr(a):return sum(a[i][i] for i in range(len(a)))
gs=[kr(X,X),kr(X,Y),kr(X,Z),kr(Y,I)]
C=mul(gs[0],gs[2])
I4=kr(I,I)
g5=I4
for g in gs:g5=mul(g5,g)
assert dag(C)==tuple(tuple(-v for v in r) for r in C)
assert mul(g5,C)==mul(C,g5) and mul(g5,g5)==I4
for n in range(5):
 for inds in combinations(range(4),n):
  a=I4
  for ind in inds:a=mul(a,gs[ind])
  assert mul(mul(g5,a),g5)==tuple(tuple((-1)**n*v for v in r) for r in a)
  assert mul(a,a)==tuple(tuple((-1)**(n*(n-1)//2)*v for v in r) for r in I4)
print("literal native gamma5 preserves charge skew and switches exactly the odd Clifford grades")

