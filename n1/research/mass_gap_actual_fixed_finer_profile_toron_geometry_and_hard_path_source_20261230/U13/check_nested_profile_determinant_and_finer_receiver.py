"""Exact finite nested-profile determinant and same-law finer covariance algebra.
Not a proof of actual fixed-period source bounds or low-height sewing.
"""
from sympy import Matrix, eye, zeros, diag, Rational, kronecker_product
from itertools import combinations
J2=Matrix([[0,1],[-1,0]])
G=diag(1,1,-1,-1); J=kronecker_product(G,J2)
checks=0

def eq(x,y):
    global checks
    assert x==y,(x,y);checks+=1

def psd(A):
    global checks
    assert A==A.T
    for k in range(1,A.rows+1):
        for subset in combinations(range(A.rows),k):
            assert A.extract(subset,subset).det()>=0
            checks+=1

for a in range(1,7):
    # Two actual paired chiral blocks in a finite algebraic model. The spin-pair
    # duplication preserves charge transpose; positive real part is explicit.
    K0=zeros(4)
    for i in (0,1):
        re=Rational(a+i+1,3);im=Rational(2*i+1,a+2)
        K0[i,i]=K0[i+2,i+2]=re;K0[i,i+2]=im;K0[i+2,i]=-im
    K=kronecker_product(K0,eye(2));I=eye(8)
    # Actual algebraic nesting B_s=R B_t; R spin scalar and charge compatible.
    B0=Matrix([[Rational(1,a+1),Rational(1,3),0,0],[0,Rational(2,5),0,0],[0,0,Rational(1,a+1),Rational(1,2)],[0,0,0,Rational(1,3)]])
    Bt=kronecker_product(B0,eye(2));Jt=J
    for k in (1,2,3):
        R0=Matrix([[Rational(k,5),Rational(1,7),0,0],[0,0,Rational(1,4),Rational(k,6)]])
        R=kronecker_product(R0,eye(2));Bs=R*Bt;Ps=Bs.T*Bs;Pt=Bt.T*Bt
        # C=1 is valid by the exact row singular value cap here.
        psd(eye(4)-R*R.T)
        psd(Pt-Ps)
        Ks=K-K*Bs.T*(eye(4)+Bs*K*Bs.T).inv()*Bs*K
        # Determinant factorization between the nested actual positive profiles.
        H=Bt*Ks*Bt.T;delta=(eye(8)+K*(Ps+Pt)).det()/(eye(8)+K*Ps).det()
        eq(delta,(I+H).det())
        eq((H*Jt).T,-H*Jt)
        # Accretivity and charge pairing give operator-norm control by the determinant ratio.
        psd(H+H.T)
        psd(delta*I-H*H.T)
        # Exact positivity/monotonic comparison for the nested strength C+1=2.
        assert delta>0 and (I+K*(Ps+Pt)).det()<=(I+2*K*Pt).det();checks+=1
print(f'{checks} exact rational nested-profile determinant, charge transpose, monotonicity and norm-bound checks passed.')
