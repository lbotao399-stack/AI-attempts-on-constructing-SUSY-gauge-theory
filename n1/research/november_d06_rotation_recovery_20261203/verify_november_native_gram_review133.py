"""Finite rational checks of R133 native Gram window algebra; not full estimates."""
from pathlib import Path
from hashlib import sha1
from itertools import product
from sympy import Matrix, eye, zeros, Rational as Q, diag

HERE = Path(__file__).resolve().parent
PINS = {
    'd06_r87/actual_scalar_source_entropy.md': 'ef917c7b875f30f4472b435d31505faea48424c1',
    'r129_research/lift_score129.md': 'ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671',
}
UPSTREAM = {
    'Walls.lean': 'a038db09c1acc7a89020d244e1c4211d05346726',
    'Series.lean': 'c8685f11c286b82fca75a4ed6041daae4240d57d',
    'Alphabet.lean': 'ac5e66ca8081a51c4a1f4ad8db9c6dac150e2d74',
}

def blob(path):
    data = path.read_bytes()
    return sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def pin_local():
    for rel, h in PINS.items():
        p = HERE.parent / rel
        if not p.is_file():
            p = HERE / Path(rel).name
        assert blob(p) == h, p

def positive_definite(A):
    # Exact rational Sylvester via successive non-pivoted Schur elimination.
    B = A.copy()
    assert B == B.T
    while B.rows:
        a = B[0, 0]
        if a <= 0:
            return False
        v = B[1:, 0]
        B = B[1:, 1:] - v*v.T/a
    return True

def realify(A):
    from sympy import re, im
    R, I = A.applyfunc(re), A.applyfunc(im)
    return R.row_join(-I).col_join(I.row_join(R))

def windows(D, H, u, radius, weight):
    n = D.rows
    A = D.T*D
    A1 = H.T*D + D.T*H
    A2 = 2*H.T*H
    B = A+u*eye(n)
    G = B.inv()
    G1 = -G*A1*G
    G2 = 2*G*A1*G*A1*G-G*A2*G
    P, P1, P2 = zeros(n), zeros(n), zeros(n)
    dist = lambda i,j: min((i-j)%n,(j-i)%n)
    Ws = [[i for i in range(n) if dist(i,j)<=radius] for j in range(n)]
    count = 0
    for j, W in enumerate(Ws):
        DW = D[:, W]
        BW = B.extract(W,W)
        C = BW.inv()
        assert A.extract(W,W) == DW.T*DW
        # For a genuine stencil crossing, local rerun of D loses rows.
        if len(W) < n:
            assert DW.T*DW != D.extract(W,W).T*D.extract(W,W)
        M = diag(*[weight**dist(i,j) for i in range(n)])
        MW = M.extract(W,W)
        Dm = M.inv()*DW*MW
        Dp = M*DW*MW.inv()
        T = Dm.T*Dp-A.extract(W,W)
        assert Dm.T*Dp == MW*A.extract(W,W)*MW.inv()
        # Relative weighted perturbation <1/2 in BW form: block positivity.
        assert positive_definite(BW.row_join(2*T).col_join((2*T.T).row_join(BW)))
        assert MW*C*MW.inv() == (Dm.T*Dp+u*eye(len(W))).inv()
        # g=1: strict gap confirmed in enclosing loop.
        X = MW*C*MW.inv()
        assert positive_definite(4/(1+u)**2*eye(len(W))-X.T*X)
        c1 = -C*A1.extract(W,W)*C
        c2 = 2*C*A1.extract(W,W)*C*A1.extract(W,W)*C-C*A2.extract(W,W)*C
        j0=W.index(j)
        for i0,i in enumerate(W):
            P[i,j],P1[i,j],P2[i,j]=C[i0,j0],c1[i0,j0],c2[i0,j0]
        count += 1
    E=B*P-eye(n)
    E1=A1*P+B*P1
    E2=A2*P+2*A1*P1+B*P2
    for j,W in enumerate(Ws):
        for i in W:
            assert E[i,j] == E1[i,j] == E2[i,j] == 0
    assert P-G == G*E
    assert P1-G1 == G1*E+G*E1
    assert P2-G2 == G2*E+2*G1*E1+G*E2
    if u == 0:
        cloud=(P+P.T)/2
        S=A*cloud-eye(n)
        assert S==A*(cloud-G)
        assert cloud-G==(G*E+E.T*G)/2
        assert positive_definite(cloud)
        # Ordered all tuple contraction, preserving repeated keys.
        def road(P,S,i,j,x):
            if not x: return P[i,j]
            return P[i,x[0]]*road(S,S,x[0],j,x[1:])
        for i in range(n):
            for k in range(3):
                assert sum(road(P,-E,i,i,x) for x in product(range(n),repeat=k+1)) == (P*(-E)**(k+1))[i,i]
                assert sum(-road(-S,-S,i,i,x)/Q(k+1) for x in product(range(n),repeat=k)) == -((-S)**(k+1))[i,i]/Q(k+1)
    return count

def main():
    pin_local()
    from sys import argv
    if len(argv)>1:
        base=Path(argv[1])
        for name,h in UPSTREAM.items():
            assert blob(base/name)==h
    count=0
    # Bounded nearest-neighbor, nonnormal rational matrices,
    # AP sign on wrap; deliberately NOT the actual physical Wilson field.
    for n in (5,6,7):
        D=2*eye(n)
        for i in range(n):
            s=-1 if i==n-1 else 1
            D[(i+1)%n,i]=s*Q(i+1,30)
            D[i,(i+1)%n]=-s*Q(1,7)
        A=D.T*D
        assert positive_definite(A-eye(n))
        H=diag(*[Q(i-2,9) for i in range(n)])
        for r in (1,2,n):
            for u in (Q(0),Q(1,3),Q(9)):
                count += windows(D,H,u,r,Q(101,100))
    from sympy import I, expand
    for a in range(1,6):
        D=Matrix([[a+I,Q(1,3)-2*I],[2+I,3-I]])
        R=realify(D)
        assert expand(R.det()-D.det()*D.det().conjugate())==0
        assert expand((R.T*R).det()-(D.det()*D.det().conjugate())**2)==0
    # Scalar guards for choosing gamma=c*g, independent of g^2+u:
    for beta in (1,3,11,29):
        g=Q(1,beta); C=Q(3); gamma=g/24
        assert 2*C*gamma/g+C*C*gamma*gamma/g**2 < Q(1,2)
        for u in (Q(0),Q(2,9),Q(81)):
            assert 2/(g*g+u)<=2*beta*beta/(1+u)
    print(f'PASS {len(PINS)} local source pins; {count} exact rectangular principal-window tilts, relative norm/shift guards, held-profile first/second jets and ordered-chain algebra; 5 realification determinant identities. Finite component checks only.')

if __name__=='__main__':
    main()
