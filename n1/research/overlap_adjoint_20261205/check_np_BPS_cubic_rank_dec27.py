"""Exact local rank obstruction for the four collective modes of BPST.
This checks exterior algebra, not the instanton measure or interacting theory.
"""
import sympy as sp
from itertools import combinations
A=sp.Matrix(6,2,lambda i,j:sp.Symbol(f"a{i}{j}"))
X=sp.Matrix(2,2,lambda i,j:sp.Symbol(f"x{i}{j}"))
M=A.row_join(A*X)
count=0
for iset in combinations(range(6),3):
    for jset in combinations(range(4),3):
        assert sp.expand(M.extract(iset,jset).det())==0
        count+=1
assert count==80
# Generic rank-breaking fluctuation may produce a linear wedge.
t=sp.symbols('t')
A0=sp.Matrix([[1,0],[0,1],[1,1]])
X0=sp.Matrix([[2,1],[1,-1]])
M0=A0.row_join(A0*X0)
assert M0.rank()==2
M1=M0.copy()
M1[2,2]+=t
assert sp.expand(M1[:,0:3].det())==t
# Split the three rows between distinct coordinate matrices: not a local cubic.
X1=sp.zeros(2); X2=sp.eye(2); X3=sp.diag(2,3)
R=sp.Matrix.vstack(A0[0,:].row_join(A0[0,:]*X1),
                   A0[1,:].row_join(A0[1,:]*X2),
                   A0[2,:].row_join(A0[2,:]*X3))
assert R.rank()==3
print(f"PASS: {count} exact generic 3x3 minors vanish; saddle perturbation and split-point countermodels nonzero")
