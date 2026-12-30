"""Exact determinant borders, projected derivatives and analytic scaling tests."""
from fractions import Fraction as Q
from itertools import product
from random import Random

from sympy import Matrix, I, Poly, diag, eye, zeros, symbols, Rational

s = symbols("s")
rand = Random(1655)


def quatern():
    a,b,c,d = (rand.randint(-2,2) for _ in range(4))
    return Matrix([[a+b*I,c+d*I],[-c+d*I,a-b*I]])


def block(k):
    return Matrix.vstack(*(Matrix.hstack(*(quatern() for _ in range(k)))
                           for _ in range(k)))


def borders():
    order_tests = odd_tests = 0
    for hard,soft in product(range(3),(1,2)):
        # A border can already be nonzero at the selected origin.
        const = diag(*[j+2 for j in range(2*hard)])
        for i in range(hard):
            const[2*i+1,2*i+1] = const[2*i,2*i]
        for case in range(3):
            base = diag(const, case*eye(2*soft)/4)
            derivative = block(hard+soft)
            quad = block(hard+soft)
            A = base + s*derivative + s*s*quad
            j = 2*hard
            D = A-diag(zeros(j),case*eye(2*soft)/4)
            # Evaluate only the required Taylor coefficients by replacing
            # the uniformly divisible soft rows by their quotients.
            E = D.copy()
            for i in range(j,D.rows):
                for q in range(D.cols):
                    E[i,q] = Poly(D[i,q],s).exquo(Poly(s,s)).as_expr()
            a = E.subs(s,0).det(method='berkowitz').expand()
            b = (const.det()*derivative[j:,j:].det()).expand()
            assert a == b and a.is_Integer and a >= 0
            for v in (-2,1):
                assert D.subs(s,v).det().expand() == v**(2*soft)*E.subs(s,v).det().expand()
            order_tests += 1
            for r,c in product(range(j,D.rows),repeat=2):
                rows,cols = list(range(j))+[r],list(range(j))+[c]
                B = E.extract(rows,cols)
                assert (B.subs(s,0).det()-const.det()*derivative[r,c]).expand()==0
                odd_tests+=1
    # Without centering, curvature of a nonzero border can cancel the derivative square.
    q = Matrix([[1+I*s-s*s/2,0],[0,1-I*s-s*s/2]])
    assert Poly(q.det(),s).nth(2)==0
    assert Poly((q-eye(2)).det(),s).nth(2)==1
    print("Even and odd minor identities",order_tests,odd_tests,"uncentered failure OK")


def coefficients():
    # Cauchy-Binet on a deliberately redundant test family.
    cases=0
    for p in range(1,7):
        from itertools import combinations
        B = Matrix(p+2,p,lambda i,j: rand.randint(-3,3))
        assert (B.T*B).det()==sum(B.extract(rows,list(range(p))).det()**2
                                    for rows in combinations(range(p+2),p))
        cases+=1
    print("Rectangular Jacobian identities",cases)


def weighted():
    # Model transverse disk on a one- or three-dimensional slice.
    # Haar factors are omitted here. Radial Jacobian is r^(p-1).
    # The active quaternion blocks have height r. Hard spectators
    # give a nonconstant factor between 1 and 2.
    n=0
    for p,l,i in product((1,2,3,6),(1,2),range(2,17)):
        t=Q(1,2**i)
        def moment(k,z):
            return z**k/k + z**(k+2)/(k+2)
        small=t**(2*l)*moment(p,t)
        Z=small+moment(p+2*l,Q(1))-moment(p+2*l,t)
        assert small/Z <= 2*(p+2*l)*t**(p+2*l)/p
        # Restricting to the soft ball gives probability 1; (R3)
        # allows the loss, tested with a polynomial vanishing there to order 2l.
        assert p*t**(p+2*l)/(p+2*l) <= t**(p+2*l)
        n+=1
    for r,p in ((2,3),(3,1)):
        decay=(Q(r,2)-Q(1,20))*(p+2)-4
        assert decay == (Q(3,4) if r==2 else Q(7,20))
        assert decay-Q(1,10)>0
    print("Weighted radial check and both parity exponents",n)


borders()
coefficients()
weighted()
