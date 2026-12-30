"""Exact finite paired Gram/Pfaffian checks; no physical p_* weight."""
from itertools import combinations, product
import sympy as S
def rot(a,b):
    return S.Matrix([[a,b],[-b,a]])
def pf4(M):
    return M[0,1]*M[2,3]-M[0,2]*M[1,3]+M[0,3]*M[1,2]
J2=rot(0,1); J=S.diag(J2,J2); n=0
for x,y,z,w in product(range(-1,2),repeat=4):
    B=S.BlockMatrix([[rot(1,x),rot(y,z)],[rot(z,w),rot(x,1)],[rot(y,1),rot(1,w)]]).as_explicit()
    G=B.T*B
    assert G*J==J*G
    P=G*J
    assert P==-P.T
    s=0
    for a,b in combinations(range(3),2):
        I=[2*a,2*a+1,2*b,2*b+1]
        s+=B.extract(I,range(4)).det()
    assert s==pf4(P)
    assert s>=0 and s*s==G.det()
    assert (S.trace(G)/2)**2>=4*s
    n+=1
print(f"PASS: {n} exact paired zero-mode volume and trace-floor identities.")
