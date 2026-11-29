"""Independent exact algebra checks for quartic_fisher_obstruction_draft.md.
No simulation of actual conditional law, no float arithmetic.
"""
import random
import sympy as s
from itertools import combinations
rng = random.Random(143)
B2=s.Matrix([[0,1],[-1,0]])

def B_for(d):
    return s.diag(*([B2]*(d//2)))

def conj_real_proj(M,B):
    return (M+B*M.conjugate()*B.T)/2

def rand_mat(d):
    return s.Matrix(d,d,lambda i,j:s.Rational(rng.randrange(-3,4),3)+s.I*s.Rational(rng.randrange(-3,4),5))

def norm2(M):
    return s.expand(sum(x*s.conjugate(x) for x in M))

def mul(a,b,dim):
    d={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(dim) if i>>k&1)
            d[i|j]=s.expand(d.get(i|j,0)+sign*x*y)
    return d

def check(A,D,F,B):
    d=B.rows
    assert A.T==-A and D.T==-D
    for T in (A,D,F):
        assert T.conjugate()==B*T*B.T
    K=s.Matrix.vstack(s.Matrix.hstack(A,F),s.Matrix.hstack(-F.T,D))
    q={(1<<i)|(1<<j):K[i,j] for i,j in combinations(range(2*d),2) if K[i,j]!=0}
    q4=mul(q,q,2*d)
    contracted=0
    for i,k in combinations(range(d),2):
        for j,l in combinations(range(d),2):
            mask=(1<<i)|(1<<k)|(1<<(d+j))|(1<<(d+l))
            actual=s.expand(q4.get(mask,s.Integer(0))/2)
            expected=s.expand(A[i,k]*D[j,l]-F[i,j]*F[k,l]+F[i,l]*F[k,j])
            assert actual==expected
            contracted+=4*B[i,k]*B[j,l]*actual
    contracted=s.expand(contracted)
    expected=s.expand(sum(B[i,k]*A[i,k] for i in range(d) for k in range(d))*sum(B[j,l]*D[j,l] for j in range(d) for l in range(d))-2*norm2(F))
    assert contracted==expected
    return contracted

count=0
for d in (2,4,8):
    B=B_for(d)
    for _ in range(12):
        R=rand_mat(d); A=conj_real_proj(R-R.T,B)
        R=rand_mat(d); D=conj_real_proj(R-R.T,B)
        F=conj_real_proj(rand_mat(d),B)
        check(A,D,F,B)
        # Tangent case: symmetric F, diagonal color blocks zero.
        T=conj_real_proj(rand_mat(d),B); T=T+T.T
        value=check(s.zeros(d),s.zeros(d),T,B)
        assert value==-2*norm2(T)
        count+=2
# Negative control: nonzero cross-coeff variance but zero exterior square.
# K=(all-ones 2x2 color tensor) ⊗ B2 is simple rank-2 form. Random ±K gives centered mean 0.
assert norm2(B2)==2
assert check(B2,B2,B2,B2)==0
print(f"PASS: {count} exact quaternionic matrix/Grassmann contraction instances; rank-2 cancellation control survives")
