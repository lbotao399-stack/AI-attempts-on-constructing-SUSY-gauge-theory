#!/usr/bin/env python3
"""Exact checks of adjoint loop holonomy matrices and spectral compression."""
import sympy as s

I=s.eye(3)
Rx=s.Matrix([[1,0,0],[0,0,-1],[0,1,0]])
Rz=s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
Ry=s.Matrix([[0,0,1],[0,1,0],[-1,0,0]])
tests=0

def nn(M):
    return all(M.extract(J,J).det()>=0 for k in range(M.rows+1)
               for J in __import__('itertools').combinations(range(M.rows),k))

for A,B in [(Rx,Rz),(Ry,Rz),(Rx,Ry),(I,Rz),(Rz,Rz)]:
    C=(I-A).T*(I-A)+(I-B).T*(I-B)
    expected=[2,2,4] if A!=I and A!=B else [0,2,2] if A==I else [0,4,4]
    assert sorted(C.eigenvals().elements() if hasattr(C.eigenvals(),'elements') else
                  [x for x,m in C.eigenvals().items() for _ in range(m)])==expected
    tests+=1
    edges=[(0,1,I),(1,2,I),(2,0,A),(1,3,I),(3,0,B)]
    D=s.zeros(15,12)
    for e,(x,y,U) in enumerate(edges):
        D[3*e:3*e+3,3*x:3*x+3]=I
        D[3*e:3*e+3,3*y:3*y+3]=-U
    L=D.T*D
    # Two path inequalities, both with length 3.
    for hol,es in [(A,[0,1,2]),(B,[0,3,4])]:
        Dsub=D[[3*e+j for e in es for j in range(3)],:]
        # Check the effective path difference vanishes on ker Dsub,
        # and its exact telescope expresses it as a 3-term row sum.
        E=s.zeros(3,12);E[:,:3]=I-hol
        calc=sum((Dsub[3*k:3*k+3,:] for k in range(3)),s.zeros(3,12))
        assert calc==E
        tests+=1
    if expected[0]:
        assert L.det()>0
        tests+=1
    # Check the G^2 spectral estimate at a certified lower shift when usable.
    if expected[0]:
        lo=s.Rational(1,32)
        assert all((L-lo*s.eye(12))[:k,:k].det()>0 for k in range(1,13))
        G=(s.Rational(1,9)*s.eye(12)+L).inv()
        invshift=1/(s.Rational(1,9)+lo)
        # The difference is exactly congruent to L-lo I by G.
        assert invshift*G-G**2==invshift*G*(L-lo*s.eye(12))*G
        tests+=2
print(f"PASS: {tests} exact loop-anchored spectral checks")
