import sympy as S
from itertools import product,permutations
I=S.I
sig=[S.eye(2),S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
tm=[sig[0]]+[-I*x for x in sig[1:]]
def row(a,b,mu,nu):return tm[mu][1,b]*tm[nu][0,a]-tm[mu][0,b]*tm[nu][1,a]
def col(a,b,mu,nu):return tm[mu][b,1]*tm[nu][a,0]-tm[mu][b,0]*tm[nu][a,1]
def lc(i,j,k,l):
 p=tuple(map(int,(i,j,k,l)))
 if len(set(p))<4:return 0
 return -(-1)**sum(p[x]>p[y] for x in range(4) for y in range(x+1,4))
def test(f,a,b,W):return S.expand(sum(f(a,b,i,j)*W[i,j] for i,j in product(range(4),repeat=2)))
def skew(W,i,j):return W[i,j]-W[j,i]
def tr(W):return S.trace(W)
W=S.Matrix(4,4,S.symbols('w:16')); D=S.Matrix(4,4,S.symbols('d:16'))
C1=D.T-S.trace(D)*S.eye(4)
C3=S.Matrix(4,4,lambda i,j:sum(lc(i,j,k,l)*D[k,l] for k,l in product(range(4),repeat=2)))
UP=W+C1/2+C3/4;DOWN=W-C1/2+C3/4
a,b,c,d,e,f=[skew(W,i,j) for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]]
r0=test(row,0,0,W);r1=test(row,1,1,W);r2=test(row,0,1,W)+test(row,1,0,W)
c0=test(col,0,0,W);c1=test(col,1,1,W);c2=test(col,0,1,W)+test(col,1,0,W)
eq=[
r0-(I*a-b-e-I*f),r1-(-I*a-b-e+I*f),test(row,0,1,W)-(tr(W)-I*c+I*d),test(row,1,0,W)-(-tr(W)-I*c+I*d),
c0-(I*a+b-e+I*f),c1-(-I*a+b-e-I*f),test(col,0,1,W)-(tr(W)-I*c-I*d),test(col,1,0,W)-(-tr(W)-I*c-I*d),
r0-r1+c0-c1-4*I*a,c0+c1-r0-r1-4*b,-r2-c2-4*I*c,r2-c2-4*I*d,-r0-r1-c0-c1-4*e,c0-c1-r0+r1-4*I*f,
tr(UP)-tr(W)+S.Rational(3,2)*tr(D),tr(DOWN)-tr(W)-S.Rational(3,2)*tr(D)]
for i,j,k,l in [(0,1,2,3),(0,2,3,1),(0,3,1,2),(1,2,0,3),(1,3,2,0),(2,3,0,1)]:
 eq.append(C3[i,j]-skew(C1,k,l))
for fn,T in [(row,UP),(col,DOWN)]:
 for i in [0,1]:eq.append(test(fn,i,i,T)-test(fn,i,i,W))
 eq.append(test(fn,0,1,T)+test(fn,1,0,T)-test(fn,0,1,W)-test(fn,1,0,W))
for i,j in product(range(4),repeat=2):eq.append(C3[i,j]+C3[j,i])
for expr in eq:assert S.expand(expr)==0,expr
assert lc(0,1,2,3)==-1
print(f'PASS: {len(eq)+1} exact symbolic Pauli, volume-dual, trace/skew inversion and improvement cancellation identities')
