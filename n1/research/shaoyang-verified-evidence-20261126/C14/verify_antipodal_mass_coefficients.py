"""Exact noncommuting complex exterior coefficient controls (not a gauge integration)."""
from itertools import combinations
from math import factorial
from sympy import I, Matrix, eye, simplify, symbols
x,y=symbols('x y', real=True)
pairs=[
    (Matrix([[1,I],[0,1],[1-I,2]]),Matrix([[0,1],[I,1],[1,0]])),
    (Matrix([[1,I],[0,1],[1-I,0],[0,2]]),Matrix([[0,1],[I,1],[1,0],[1,-I]])),
]
def psd_exact(m):
    m=m.applyfunc(simplify)
    assert m==m.H
    for r in range(1,m.rows+1):
        for j in combinations(range(m.rows),r):
            d=simplify(m.extract(j,j).det())
            assert d.is_nonnegative is True, (r,j,d)
count=0
for U,V in pairs:
    H=(U*U.H).applyfunc(simplify); K=(V*V.H).applyfunc(simplify)
    n=H.rows
    assert ((H*K-K*H).applyfunc(simplify))!=Matrix.zeros(n)
    A=eye(n)+x*H+y*K
    for r in range(n+1):
        inds=list(combinations(range(n),r))
        E=Matrix([[A.extract(i,j).det().expand() for j in inds] for i in inds])
        for a in range(r+1):
            for b in range(r+1-a):
                C=E.applyfunc(lambda z:z.coeff(x,a).coeff(y,b))
                cap=(H.trace()**a*K.trace()**b)/(factorial(a)*factorial(b))
                psd_exact(C)
                psd_exact(cap*eye(len(inds))-C)
                count+=1
print(f'PASS: {count} exact complex noncommuting exterior coefficient/cap cases, including all occupation degrees')
