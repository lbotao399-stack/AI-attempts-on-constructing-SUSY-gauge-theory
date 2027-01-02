"""Exact rational diagnostic for the original -1/2 ReTr(i Pauli U) read."""
from fractions import Fraction as F
from itertools import product

def z(a=0,b=0): return (F(a),F(b))
def plus(x,y): return (x[0]+y[0],x[1]+y[1])
def times(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x): return (x[0],-x[1])
def mul(A,B):
    return tuple(tuple(plus(times(A[i][0],B[0][j]),times(A[i][1],B[1][j])) for j in range(2)) for i in range(2))
def adj(A): return tuple(tuple(conj(A[j][i]) for j in range(2)) for i in range(2))
I=((z(1),z()),(z(),z(1)))
ipauli=(((z(),z(0,1)),(z(0,1),z())),((z(),z(1)),(z(-1),z())),((z(0,1),z()),(z(),z(0,-1))))
def matrix(a,b,c,d): return ((z(a,d),z(c,b)),(z(-c,b),z(a,-d)))
def colors(U): return tuple(-F(1,2)*(mul(E,U)[0][0][0]+mul(E,U)[1][1][0]) for E in ipauli)
def chord2(U): return 2-U[0][0][0]-U[1][1][0]
def stereo(t):
    n=sum(q*q for q in t); return ((1-n)/(1+n),*(2*q/(1+n) for q in t))
Q=[stereo(t) for t in product(map(F,[-1,0,1]),repeat=3)] + [(-1,0,0,0),(1,0,0,0)]
for a,b,c,d in Q:
    U=matrix(a,b,c,d); r2=chord2(U)
    assert mul(U,adj(U))==I
    assert colors(U)==(b,c,d)
    assert sum(x*x for x in colors(U))==r2-r2*r2/4
    assert all(x*x<=r2 for x in colors(U))
for q,u,v in product(Q[:8],Q[:8],Q[:8]):
    P=matrix(*q); U=matrix(*u); V=matrix(*v)
    face=mul(mul(U,V),mul(adj(U),adj(V)))
    based=mul(mul(P,face),adj(P))
    r2=chord2(face)
    assert chord2(based)==r2
    assert sum(x*x for x in colors(based))==r2-r2*r2/4
    assert all((sign*x)**2<=r2 for sign in (-1,1) for x in colors(based))
print(f'PASS: {len(Q)} exact normalized Pauli coordinates; {8**3} exact ordered prefix-face-reverse products; factor one and signed chord cap.')
