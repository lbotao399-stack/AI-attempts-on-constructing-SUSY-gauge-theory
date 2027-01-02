"""Exact source spin matrices and independent rank sanity tests (not native RG replay)."""
import sympy as S
import random
I=S.I
g=[S.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   S.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   S.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   S.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=S.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
checks=0
for G in g:
    assert G.conjugate().T*G==S.eye(4);checks+=1
for r in range(4):
    for s in range(4):
        for m in range(4):
            H=g[r]*g[s]*g[m]
            for a in range(4):
                assert sum(S.Abs(H[a,j]) for j in range(4))==1;checks+=1
Jp=C[:2,:2];assert Jp.T==-Jp and Jp.conjugate().T*Jp==S.eye(2);checks+=2
# Toy invertible blocks: finite exact rank lower consequence only,
# not a claim these are the selected native transfer matrices.
rng=random.Random(922)
for n,m in [(8,2),(12,4),(12,2),(16,4)]:
    J=S.diag(*([Jp]*(n//2)))
    for _ in range(12):
        A=S.eye(n)
        for __ in range(n*2):
            a,b=rng.sample(range(n),2);E=S.eye(n);E[a,b]=rng.choice([-2,-1,1,2]);A=E*A
        M=A*J*A.T;D=M[m:,m:]
        assert M.T==-M and M.det()!=0;checks+=1
        assert D.rank()>=n-2*m;checks+=1
print(f'PASS {checks} exact spin monomial-row, charge block, and toy rank checks.')
