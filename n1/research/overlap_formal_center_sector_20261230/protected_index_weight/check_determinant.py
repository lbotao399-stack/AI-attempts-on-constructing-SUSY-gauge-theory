"""Exact matrix fixtures for (D2)–(D5), (D7), (D9), (D10).
These paired reflection matrices test the algebra, not lattice probabilities.
"""
from math import isqrt
from sympy import (I, Matrix, Poly, Rational as Q, binomial, cancel, diag,
                   expand, eye, interpolate, kronecker_product, prod, symbols,
                   zeros)

n = 4
G = diag(*([1]*n+[-1]*n))
J = Matrix([[0,1],[-1,0]])
C = kronecker_product(-G, J)
K = diag(1,Q(1,2),Q(1,3),Q(1,4))
x = symbols('x')


def clean(A):
    return A.applyfunc(lambda a: expand(cancel(a)))


def pf(A):
    """Skew Gaussian elimination using actual coordinate order."""
    if not A.rows:
        return Q(1)
    A = Matrix(clean(A))
    assert A == -A.T
    j = next((j for j in range(1,A.rows) if A[0,j]),None)
    if j is None:
        return Q(0)
    A.row_swap(1,j)
    A.col_swap(1,j)
    v = A[0,1]
    B = A[:2,2:]
    return cancel((1 if j == 1 else -1)*v*pf(A[2:,2:] - B.T*J*B/v))


def spin(X):
    return kronecker_product(X,eye(2))


def bilinear(C0,D,Z,k):
    # degree <= number of quaternionic slots
    pts = [(j,pf(C0*spin(D+j*Z))) for j in range(D.rows+1)]
    return expand(interpolate(pts,x)).coeff(x,k)


def turn(d,i,j,t):
    O = eye(d)
    O[i,i] = O[j,j] = (1-t*t)/(1+t*t)
    O[j,i] = 2*t/(1+t*t)
    O[i,j] = -O[j,i]
    return clean(O)


def reflection(s,sign,rot):
    # s protected quaternionic zero lines. Every mixed block has height c.
    P = zeros(2*n)
    Hred = Q(1)
    for i in range(n):
        if i < s:
            P[i,i] = P[n+i,n+i] = (1-sign)//2
        else:
            c,d = [(Q(5,13),Q(12,13)),(Q(8,17),Q(15,17)),
                   (Q(7,25),Q(24,25)),(Q(3,5),Q(4,5))][i]
            P[i,i],P[n+i,n+i] = c*c,d*d
            P[i,n+i] = P[n+i,i] = c*d
            Hred *= c*c
    O = eye(n) if not rot else turn(n,0,3,Q(1,3))*turn(n,1,2,Q(1,5))
    W = diag(O,O)
    H = W*(2*P-eye(2*n))*W.T
    D = (eye(2*n)+G*H)/2
    assert H*H == eye(2*n) and D.T*D == (D.T+D)/2
    assert (G*(eye(2*n)-D)).trace() == sign*s
    assert D.rank() == 2*n-s
    assert bilinear(C,D,eye(2*n),s) == Hred
    return D,Hred


def ch(D,w):
    return D[n:,n:] if w == 1 else D[:n,:n]


def eigen_lower(A):
    # Rational lower enclosures with multiplicity, even at degeneracy.
    p = Poly(clean(A).charpoly(x).as_expr(),x,domain='QQ')
    ans = []
    for (lo,hi),mult in p.intervals(eps=Q(1,10**12)):
        assert hi >= 0
        ans += [max(lo,0)]*mult
    assert len(ans) == A.rows
    return sorted(ans,reverse=True)


def root_lower(y):
    return Q(isqrt(int(y*10**24)),10**12)


def price_test(X,Y,w):
    D,h = X
    D1,h1 = Y
    A = ch(D,w)
    B = ch(D1,w)
    assert B.det() == h1       # desired side has no opposite zero
    R = A.pinv()
    P0 = eye(n)-R*A
    assert (A+P0).det() == h
    E = Matrix.hstack(*A.nullspace()) if A.nullspace() else zeros(n,0)
    gram = (E.T*K*K*E).det()/(E.T*E).det()
    P = eye(n)-(K*E)*(K*E).pinv()
    assert (A+K*K).det() == h*gram*(eye(n)+P*K*R*K*P).det()
    F = (E.T*B*E).det()/(E.T*E).det()
    assert 0 < F <= 1
    Delta = K.inv()*(B-A)*K.inv()
    ts = eigen_lower(K*R*K)
    ls = [root_lower(y) for y in eigen_lower(Delta.T*Delta)]
    # Each scalar direction occurs twice over C. The price square root cancels.
    price = prod(1+t*l for t,l in zip(ts,ls))
    assert h1 <= h*F*price


def disk_test(V,tau,z):
    D,h = V
    H = G*(2*D-eye(2*n))
    W = turn(2*n,3,7,z)
    j = 0 if tau > 0 else n
    W = turn(2*n,j,j+3,z)*W
    H1 = clean(W*H*W.T)
    assert clean(H1*H1) == eye(2*n)
    D1 = clean((eye(2*n)+G*H1)/2)
    # Opposite sign probe. Kernel starts in M_{-tau}.
    w = -tau
    A,B = ch(D,w),ch(D1,w)
    C0 = kronecker_product(w*eye(n),J)
    v = bilinear(C0,B,K*K,1)
    assert v == expand((B+x*K*K).det()).coeff(x,1)
    R = A.pinv()
    g = (K*K*(eye(n)-R*A)).trace()
    assert bilinear(C0,A,K*K,1) == g*h
    # Ordinary probe, on the opposite chirality to V's kernel.
    A0,B0 = ch(D,tau),ch(D1,tau)
    assert pf(-C0*spin(B0)) == expand(B0.det())
    if z.is_real:
        Hred = bilinear(C,D1,eye(2*n),1)
        g1 = (K*K*(eye(n)-B.pinv()*B)).trace()
        assert v == Hred*g1
        assert B0.det() == Hred
        if z == Q(1,3):
            assert Hred == v == 0  # one extra accidental opposite pair
    else:
        # Cauchy–Binet column-volume step in D10 for a complex perturbation.
        L = K.inv()*(B-A)*K.inv()+z*eye(n)
        X = Matrix.vstack(A,K)
        Y = Matrix.vstack(eye(n),L*K)
        Z = clean(X.H*Y)
        assert Z == clean(B+z*K*K)
        assert expand(Z.det()*Z.det().conjugate()) <= clean(X.H*X).det()*clean(Y.H*Y).det()


def krylov():
    H = Matrix(12,12,lambda i,j: int(i==j)+Q(int(abs(i-j)==1),5))
    H1 = H.copy()
    H1[0,0] += Q(1,6)
    W = diag(*[2**i for i in range(12)])
    P = zeros(12)
    for k in range(1,7):
        j = k-1
        def term(X):
            return X*(eye(12)-X**2/256)**j*binomial(2*j,j)/4**j
        P += term(H1)-term(H)
        assert (W*P*W).rank() == 2*k-1


if __name__ == '__main__':
    count = 0
    for parity in (0,1):
        for chi in (-1,1):
            U = reflection(parity+2,chi,True)
            for tau in (-1,1):
                V = reflection(parity,tau,False)
                price_test(V,U,chi)
                price_test(U,V,tau)
                count += 2
    print(f'Directional comparisons and kernel Gram identities {count}',flush=True)
    for tau in (-1,1):
        V = reflection(1,tau,False)
        for z in (Q(1,7),Q(1,3),(1+I)/8):
            disk_test(V,tau,z)
    print('Chiral Pfaffian ray tests 6, including two rank losses',flush=True)
    krylov()
    print('Weighted polynomial difference ranks 6')
