"""Exact rational checks of the pressure pencil and its conditional weights.

Each scalar coordinate stands for a quaternionic doublet (two complex
slots). These small coisometries check the linear algebra, not the law.
"""
from sympy import (Matrix, Rational as R, symbols, cancel, diag, eye,
                   zeros, prod)

z = symbols('z')
delta = R(1,156)
I = eye(4)
I2 = eye(2)


def turn(i, j, t):
    O = eye(4)
    O[i,i] = O[j,j] = (1-t*t)/(1+t*t)
    O[j,i] = 2*t/(1+t*t)
    O[i,j] = -O[j,i]
    return O


def nle(D):
    """Nonpositive eigenvalues of a rational symmetric 2 by 2."""
    assert D == D.T
    d, t = D.det(), D.trace()
    if d < 0:
        return 1
    if d == 0:
        return 1 if t > 0 else 2
    return 2 if t < 0 else 0


def reduced(D):
    a = (D + z*eye(D.rows)).det().as_poly(z)
    return next(u for u in reversed(a.all_coeffs()) if u)


def exact_case(A, O, p):
    assert O.T*O == I
    Q = O[:,:2].T
    B = A+Q.T*Q
    assert all((B-delta*I)[:j,:j].det() > 0 for j in range(1,5))
    H = A**p * O[:,2:]
    G = H.T*H
    P = I-H*G.inv()*H.T
    W = P*Q.T
    M = W.T*W
    assert M.det() > 0
    F = H.T*A*H
    assert nle(F-delta*G) == 0
    C = H.T*A*W
    A11 = W.T*A*W
    E = A11-C.T*F.inv()*C
    R0 = W-H*F.inv()*C
    J = R0.T*R0
    H1 = A*H
    assert P*W == W and R0.T*H1 == zeros(2)
    assert R0.T*A*R0 == E
    assert H1.T*(A+P).inv()*W == zeros(2)
    hard = F.det()/G.det()
    assert reduced(A) == hard*reduced(M.inv()*E)
    assert reduced(A) == hard*J.det()/M.det()*reduced(J.inv()*E)
    S = A11-z*M-C.T*(F-z*G).inv()*C
    assert cancel((A-z*I).det()-(F-z*G).det()*S.det()/(G.det()*M.det())) == 0
    Y = (I-P)*B.inv()*W
    if p == 1:
        assert (I-P)*B.inv()*Q.T == zeros(4,2)
        assert R0-W == Y*M.inv()*E
    U = H.T*(R0-W)
    rem = E-z*J-z**2*U.T*(F-z*G).inv()*U
    assert (S-rem).applyfunc(cancel) == zeros(2)
    heights = list(A.diagonal())
    levels = [R(1,40000),R(1,20000),R(1,10000),R(1,5000),
              R(1,2500),R(1,1000),R(1,500),R(1,312)]
    samples = []
    for i, a in enumerate(heights[:2],1):
        assert nle(E-a*M) <= i if a != 0 else nle(E) == i
        assert 2-nle(a*M-E) < i
        assert nle(E-a/(1-(a/delta)**(2*p))*M) >= i
    for x in levels:
        frac = (x/delta)**(2*p)
        raw = sum(1 for a in heights if a <= x)
        coarse = nle(E-x*M)
        assert nle(S.subs(z,x)) == raw
        assert coarse <= raw <= nle(E-x/(1-frac)*M)
        # When both coarse slots are clipped the product is rational.
        # Test the normalized probabilities below on these common intervals.
        if coarse == 2:
            w = prod(max(a,x) for a in heights)
            wp = hard*x*x
            assert wp <= w <= wp/(1-frac)**raw
            samples.append((x,w,wp))
    return samples


def conditional():
    # Simultaneously use a positive and an extra-zero field.
    # An unmixed second coordinate makes every clipped product rational.
    O = turn(0,2,R(1,7))
    h0 = O[:,2:]
    Q = O[:,:2].T
    stats = []
    x = R(1,5000)
    for u in (0,R(1,5000),R(1,1000)):
        A = diag(u,R(1,400),R(1,2),1)
        H = A*h0
        P = I-H*(H.T*H).inv()*H.T
        W = P*Q.T
        F = H.T*A*H
        E = W.T*(A-A*H*F.inv()*H.T*A)*W
        direct = list(A.diagonal())
        coarse = list(((W.T*W).inv()*E).diagonal())
        hard = F.det()/(H.T*H).det()
        row = []
        for hs, scale in ((direct,1),(coarse,hard)):
            # Right logarithmic derivative at ties.
            w = scale*prod(z if a <= x else a for a in hs)
            count = 2*sum(1 for a in hs if a <= x)
            assert (2*z*w.diff(z)-count*w).expand() == 0
            row.append((w,count))
        stats.append(row)
    assert any(row[0][1] > row[1][1] for row in stats)
    for j in (0,1):
        W = sum(row[j][0] for row in stats)
        assert (2*z*W.diff(z)-sum(row[j][0]*row[j][1]
                                 for row in stats)).expand() == 0
    w = sum(row[0][0] for row in stats).subs(z,x)
    wp = sum(row[1][0] for row in stats).subs(z,x)
    assert wp <= w <= wp/(1-(x/delta)**2)**2


if __name__ == '__main__':
    count = 0
    for t in (R(1,8),R(1,5)):
        O = turn(0,2,t)*turn(1,3,R(1,9))*turn(0,3,R(1,11))
        for a in (0,R(1,20000)):
            for p in (1,2,3):
                assert exact_case(diag(a,R(1,2500),R(1,2),1),O,p)
                count += 1
    conditional()
    print('Exact determinant pencils and reduced products',count)
    print('Inertia comparisons including ties',8*count)
    print('Joint floor-law example with rank changes and unequal counts passed')
