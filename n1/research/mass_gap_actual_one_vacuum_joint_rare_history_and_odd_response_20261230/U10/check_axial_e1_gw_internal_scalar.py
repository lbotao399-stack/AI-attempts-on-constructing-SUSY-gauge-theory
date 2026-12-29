"""Independent exact finite algebra regression for the raw axial E1 two-D scalar.
Not a physical normalized continuum test or proof of the detector tail.
"""
from itertools import combinations
from functools import lru_cache
from sympy import Matrix, Rational, eye, diag, zeros, kronecker_product, trace
J = Matrix([[0, 1], [-1, 0]])
checks = 0

def plane(n, i, j, t):
    R = eye(n)
    c = (1-t*t)/(1+t*t)
    s = 2*t/(1+t*t)
    R[i,i] = R[j,j] = c
    R[i,j] = -s
    R[j,i] = s
    return R

def assert_eq(x, y):
    global checks
    assert x == y, (x, y)
    checks += 1

for nsite in (2, 3):
    nc = 2*nsite
    G0=diag(*([1]*nsite+[-1]*nsite))
    Gamma=kronecker_product(G0,eye(2)); C=kronecker_product(G0,J)
    N=2*nc; I=eye(N)
    for seed in range(1,5):
        # Pair chirality sectors, conjugate by separate rational site rotations.
        # This is nontrivial in space when F is not constant, and has no D zero mode.
        V=eye(nc)
        for x in range(nsite): V=V*plane(nc,x,nsite+x,Rational(seed+x+1,seed+x+4))
        P=eye(nc)
        for x in range(nsite-1):
            P=P*plane(nc,x,x+1,Rational(1+seed+x,3+seed+x))
            P=P*plane(nc,nsite+x,nsite+x+1,Rational(1+x,3+seed+x))
        V=P*V*P.T
        D=kronecker_product((eye(nc)+V)/2,eye(2))
        K=(I-D)*C.inv()
        G=D.inv()*K
        assert_eq(D*Gamma+Gamma*D,2*D*Gamma*D)
        assert_eq(D.T*C,C*D)
        assert_eq(G.T,-G)
        assert_eq(D*G,K)
        @lru_cache(None)
        def wick(word):
            if len(word)%2: return 0
            if not word:return 1
            return sum((-1)**(j+1)*G[word[0],word[j]]*wick(word[1:j]+word[j+1:]) for j in range(1,len(word)))
        for profile in ([1]*nsite,[(-1)**x*Rational(x+seed,seed+1) for x in range(nsite)], [1]+[0]*(nsite-1)):
            F=kronecker_product(diag(*(profile+profile)),eye(2))
            A=C*F*D*Gamma; AK=A*K; Q=A*D
            assert_eq(trace(AK), 0)
            assert_eq(AK.T,(I-D)*Gamma*D*F)
            assert_eq(AK.T,(I-D)*Gamma*F*D+(I-D)*Gamma*(D*F-F*D))
            assert_eq(D*F*Gamma,F*(2*D-I)*Gamma*D+(D*F-F*D)*Gamma)
            assert_eq(F*(2*D-I)*Gamma*K,-F*(I-D)*Gamma*C.inv())
            # Each tested W is an ordered monomial; left differentiation sign (-1)^pos.
            terms=[(i,j,Q[i,j]) for i in range(N) for j in range(N) if Q[i,j]]
            for degree in (0,2,4):
                # Include separated/overlapping algebraic labels, not a geometric tail test.
                words=list(combinations(range(N),degree))
                if len(words)>40: words=words[::max(1,len(words)//40)][:40]
                for W in words:
                    lhs=sum(v*wick((i,j)+W) for i,j,v in terms)
                    rhs=-trace(AK)*wick(W)
                    for pos,k in enumerate(W):
                        deriv=W[:pos]+W[pos+1:]
                        rhs+=sum(AK[l,k]*(-1)**pos*wick((l,)+deriv) for l in range(N))
                    assert_eq(lhs,rhs)
print(f'{checks} exact rational matrix and Grassmann-Wick checks passed (GW, C-transpose, centered EOM, zero scalar, external derivative signs).')
