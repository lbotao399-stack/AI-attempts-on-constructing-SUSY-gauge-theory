"""Finite exact complex Gram-cone algebra checks, not a Lean replay."""
import sympy as S
from itertools import product
I=S.I; n=0
for x,y,z,w in product(range(-2,3),repeat=4):
    A=S.Matrix([[1+I*x,y+I],[z-I*w,1-I]])
    B=S.Matrix([[x+I*z,1-I*y],[w+I,2-I]])
    G=S.simplify(A.H*A+(B.H*B).T)
    assert (G-G.H).applyfunc(S.simplify)==S.zeros(2)
    p0=(G[0,0]+G[1,1])/2
    p3=(G[0,0]-G[1,1])/2
    p1=(G[0,1]+G[1,0])/2
    p2=(G[1,0]-G[0,1])/(2*I)
    vals=list(map(S.simplify,[p0,p1,p2,p3]))
    assert all(v.is_real for v in vals)
    assert vals[0]>=0
    det=S.simplify(G.det())
    assert det>=0 and S.simplify(vals[0]**2-sum(v*v for v in vals[1:])-det)==0
    n+=1
print(f"PASS: {n} exact complex Gram-plus-transpose forward-cone checks.")
