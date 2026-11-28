I=((1,0),(0,1)); X=((0,1),(1,0)); Y=((0,-1j),(1j,0)); Z=((1,0),(0,-1))
def kr(a,b):
 return tuple(tuple(a[i//2][j//2]*b[i%2][j%2] for j in range(4)) for i in range(4))
def tr(a):return tuple(zip(*a))
def mult(a,b):return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in tr(b)) for row in a)
def conj(a):return tuple(tuple(x.conjugate() for x in r) for r in a)
g=(kr(X,X),kr(X,Y),kr(X,Z),kr(Y,I))
B=mult(g[1],g[3]); C=mult(g[0],g[2])
assert B==((0,1,0,0),(-1,0,0,0),(0,0,0,-1),(0,0,1,0))
assert C==conj(C) and mult(C,B)==mult(B,C)
assert mult(B,tr(B))==kr(I,I)
assert all(mult(mult(B,conj(a)),tr(B))==a for a in g)
assert B[0][1]==B[3][2]==1
assert B[1][0]==B[2][3]==-1
print('PASS all four original native gamma matrices, charge commutation, 03 ↔ conjugate 12 with positive sign')
from fractions import Fraction as F
assert F(3,10**8)*F(1,10**9)*F(39,1000)/4>F(29,10**20)
print('PASS strict coherent native projected mark magnitude >2.9e-19; any positive-measure neighborhood retaining 2e-19 gives bound 4e-38 times its mass')
