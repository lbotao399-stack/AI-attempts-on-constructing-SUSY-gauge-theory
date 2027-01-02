"""Exact diagnostics for the ordered source sign and quaternionic pairs.

The small half-overlap test matrices obey the algebraic native symmetries;
they are not asserted to be physical gauge configurations or RG data.
"""
from functools import lru_cache
from itertools import permutations
from random import Random
from sympy import Matrix, I, Rational as Q, eye, zeros, diag, kronecker_product, factorial
rng=Random(1702)
J0=Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
Gamma0=diag(1,1,-1,-1)
g0=Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
J=kronecker_product(eye(2),J0)
Gamma=kronecker_product(eye(2),Gamma0)
C=-J*Gamma
R=Matrix([[0,1],[-1,0]])
D=(eye(8)+Q(3,5)*eye(8)+Q(4,5)*kronecker_product(R,g0))/2
assert D.T*C==C*D and D.conjugate().T==Gamma*D*Gamma
assert J*D.conjugate()*J.inv()==D
def pf(A):
    @lru_cache(None)
    def rec(ids):
        if not ids:return 1
        return sum((-1)**(j+1)*A[ids[0],ids[j]]*rec(ids[1:j]+ids[j+1:]) for j in range(1,len(ids)))
    return rec(tuple(range(A.rows)))
def perm_sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def field_word(A,f,g):
    N=A.rows;r=(N-2)//2
    total=0
    for p in permutations(range(N)):
        z=perm_sign(p)*f[p[0]]*g[p[1]]
        for j in range(r):z*=A[p[2+2*j],p[3+2*j]]
        total+=z
    return total/(2**r*factorial(r))
count_sign=0
for N in [2,4,6]:
    for repeat in range(4):
        source=Matrix(N,N,lambda i,j:rng.randint(-3,3))
        A=source-source.T
        if A.det()==0: continue
        f=Matrix(1,N,lambda i,j:rng.randint(-3,3))
        g=Matrix(1,N,lambda i,j:rng.randint(-3,3))
        assert field_word(A,f,g)==-pf(A)*(f*A.inv()*g.T)[0]
        count_sign+=1
count=0
for m in [Q(1,7),Q(2,3),Q(3,4)]:
    Dm=m*eye(8)+(1-m)*D
    K=(eye(8)-D)*Dm.inv()
    assert (K+K.conjugate().T)/2==m*K*K.conjugate().T
    assert K.T*C==C*K and K.conjugate().T==Gamma*K*Gamma
    assert J*K.conjugate()*J.inv()==K
    for r in [1,2,3]:
        for repeat in range(6):
            Fs=[];ss=[]
            for k in range(r):
                sig=rng.choice([1,-1])
                f=Matrix(1,8,lambda i,j:0 if Gamma[j,j]!=sig else rng.randint(-2,2)+I*rng.randint(-2,2))
                if repeat==0 and k>0:
                    f=Fs[0];sig=ss[0]
                Fs.extend([f,f.conjugate()*J]);ss.extend([sig,sig])
            F=Matrix.vstack(*Fs)
            Jr=kronecker_product(eye(r),Matrix([[0,1],[-1,0]]))
            S=diag(*ss)
            G=F*K*F.conjugate().T
            M=F*K*C.inv()*F.T
            assert F.conjugate()*J==Jr*F
            assert (M-G*S*Jr).applyfunc(lambda z:z.expand())==zeros(2*r)
            assert (M.T+M).applyfunc(lambda z:z.expand())==zeros(2*r)
            assert (Jr*G.conjugate()*Jr.inv()-G).applyfunc(lambda z:z.expand())==zeros(2*r)
            sign=1
            for s in ss[::2]:sign*=s
            assert (sign*pf(M)).expand()>=0
            for eps in [Q(1,100),Q(1,2)]:
                H=(G+eps*eye(2*r))*S*Jr
                assert (H.T+H).applyfunc(lambda z:z.expand())==zeros(2*r) and (sign*pf(H)).expand()>0
            count+=1
print(f"Exact native ordered-word sign on {count_sign} skew matrices; quaternionic complete pair algebra on {count} mixed/rank-deficient paired cases.")
