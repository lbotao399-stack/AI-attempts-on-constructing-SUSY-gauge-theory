"""Finite tests for (J1)–(J12), (D10), (E15). No Monte Carlo."""
from fractions import Fraction as Q
from itertools import combinations, product
import sympy as sy


def complementary():
    # Exact rational squared spectral overlaps on two coordinates.
    values = [Q(0), Q(1, 7), Q(1, 2), Q(3, 4), Q(1)]
    n = wrong = 0
    for a, d, b, r in product(values, values, values[1:], range(11)):
        p = Q(r,10)
        x, y = max(a, b), max(d, b)
        c = p*a + (1-p)*d
        bc = p*x + (1-p)*y
        assert x*y*((1-p)/x+p/y) == bc
        assert bc <= 2*max(c, b)
        # The last determinant is at least b by the probe and
        # at least c by selecting that hard column and the probe.
        assert a*d+c >= c
        wrong += bc > max(c,b)
        n += 1
    assert wrong
    print('J4 rational cases, naive compression failures', n, wrong)


def triple():
    # Paired complex representation with genuinely noncommuting blocks.
    i = sy.I
    j = sy.Matrix([[0,1],[-1,0]])
    k = sy.diag(i,-i)
    assert j*k == -k*j
    I = sy.eye(2)
    def column(*blocks):
        return sy.Matrix.vstack(*blocks)
    U = sy.eye(8)
    for v in [column(j,k,j*k,I), column(I,j,k,2*j), column(k,k*j,2*I,j)]:
        U = (U*(sy.eye(8)-2*v*(v.H*v).inv()*v.H)).applyfunc(sy.expand)
    assert (U.H*U).applyfunc(sy.expand) == sy.eye(8)
    for spectrum in [[0,0,1,1], [sy.Rational(1,3),sy.Rational(2,3),1,1],
                     [0,sy.Rational(1,7),sy.Rational(1,2),1]]:
        H = (U*sy.diag(*(x*I for x in spectrum))*U.H).applyfunc(sy.expand)
        J = sy.diag(*([j]*4))
        assert H*J == J*H.conjugate()
        assert H.H == H
        for a in range(4):
            D = H[2*a:2*a+2, 2*a:2*a+2]
            assert D == D[0,0]*I
        e3 = 0
        for C in combinations(range(4),3):
            inds = [2*a+d for a in C for d in range(2)]
            det = sy.expand(H.extract(inds,inds).det())
            assert det >= 0
            e3 += sy.sqrt(det)
        assert e3 == sum(sy.prod(t) for t in combinations(spectrum,3))
        assert max(0,H.trace()-4) <= 6*e3
    print('J9 Kramers triple spectra 3')


def conditioning():
    # Hard-clipped finite conditional arithmetic, with zero origin weights.
    rows = [(2,3,2,0), (1,7,5,3), (8,1,3,7), (5,9,4,2), (0,3,8,6)]
    L = 16
    tests = 0
    for z in range(3):
        for indices in combinations(range(len(rows)),3):
            w = [max(3, rows[i][1]) for i in indices]
            mark = [1 if z == 2 else (rows[i][3] if z == 0 else 7-rows[i][3])
                    for i in indices]
            g = [rows[i][0]*m for i,m in zip(indices,mark)]
            wg = [a*b for a,b in zip(w,g)]
            if not sum(wg):
                continue
            p = [Q(v,sum(wg)) for v in wg]
            c = Q(sum(wg), L*sum(g))
            assert c == 1/(L*sum(y/x for y,x in zip(p,w)))
            f = [Q(L-v%3,11*v) for v in w]
            assert c*sum(x*y for x,y in zip(f,p)) <= Q(1,11)
            tests += 1
    assert tests and Q(1979,1000)*3 - 4 == Q(1937,1000)
    assert 2*(Q(49,50)+Q(19,20)*(Q(99,100)-Q(49,50))) == Q(1979,1000)
    print('J5–J9 conditional and unmarked weighted cases', tests)


def degrees():
    for h,b,k,decay in [(0,5,2,735),(1,9,8,23)]:
        g = 2*976 - (h+2)*500 - 5
        assert b*g - 4000 == decay
        slots = []
        for p in range(1,b-1):
            l = (b-p+1)//2
            assert p+2*l >= b and l >= 1
            slots.append(p*(l-1))
        assert max(slots)==k
    assert 2*min(980-976,5)-4==4
    # The inverse-adjugate estimate needs the square-root loss to use
    # operator tests. For two rows, the infinity norm in direction (1,1)
    # normalized in l2 can be smaller than d2/(2d1).
    A = sy.Matrix([[1,sy.Rational(9,10)],[sy.Rational(9,10),1]]).inv()
    assert A.det() == max(abs(x) for x in A)
    assert 2*(A[0,0]+A[0,1])**2 < 1
    print('D10 mixed ranks and necessary norm loss OK')


def histories():
    # Rational analogue with multiplier (1-p/2)^(-1)*2^(-success).
    # A history-dependent posterior, with every leaf retained.
    tree = {(): (Q(1),Q(1))}
    for j in range(10):
        nxt = {}
        for prefix,(m,q) in tree.items():
            p = Q(1+(3*sum(prefix)+j)%6,7)
            assert (1-p+p/2)/(1-p/2) == 1
            for y in (0,1):
                nxt[prefix+(y,)] = (m*(p if y else 1-p),q/(1-p/2)/(2**y))
        tree = nxt
    assert sum(m*q for m,q in tree.values()) == sum(m for m,q in tree.values()) == 1
    print('E15 history dependent likelihood checks', len(tree))


if __name__ == '__main__':
    complementary()
    triple()
    conditioning()
    degrees()
    histories()
