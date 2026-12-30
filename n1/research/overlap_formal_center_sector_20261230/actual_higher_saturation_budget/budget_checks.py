"""Small exact adversarial diagnostics. The lists here are algebraic inputs only."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod


def coefficient_list(exponent, xs):
    p = [0] * exponent + [Q(1)]
    for x in xs:
        s = x*x
        w = [0] * (len(p) + 2)
        for i, c in enumerate(p):
            w[i] += c*s
            w[i+2] += c*(1-s)
        p = w
    return p


def singular(a=Q(1, 4)):
    cases = 0
    trends = 0
    for xs in combinations_with_replacement(map(Q, [0, '1/32', '1/8', '1/4',
                                                     '3/8', '4/5', 1]), 4):
        for h in (0, 1):
            p = coefficient_list(h, xs)
            c, nxt = p[h], p[h+2]
            d = prod(x*x for x in xs[1:])
            assert c == xs[0]**2*d
            last = nxt
            cost = Q(0)
            for ell in range(11):
                trace = 2*h+4*sum((1-x*x)**(ell+1) for x in xs)
                residual = nxt-c*cost
                check = sum((1-x*x)**(ell+1)*prod(y*y for j,y in enumerate(xs)
                                                   if j != i) for i,x in enumerate(xs))
                assert check == residual and 0 <= residual <= last
                if not c:
                    assert residual == nxt == d
                if xs[0] <= a and (ell+1)*a*a <= Q(1, 2):
                    assert d <= 2*residual and (xs[0]*d)**2 <= 2*c*residual
                if residual < last:
                    trends += 1
                cost += (trace-2*h)/4
                last = residual
            deficit = 2*h+4*sum(1-x*x for x in xs)
            for k in range(len(p)):
                assert (deficit-2*k)*p[k] <= 2*(k+2)*(p+[0,0])[k+2]
            if c:
                lo = Q(0)
                for j in range(3):
                    T = 4**j * 16
                    M = (1-xs[0]**2)**T
                    tr = sum((1-x*x)**(2*T) for x in xs)
                    assert M*M <= tr <= (2*M)**2
                    lo += 2**j * M
                assert 2*lo*xs[0] <= 8*a
                if a/4 <= xs[0] <= a:
                    assert 16*lo*xs[0] >= a
                if xs[0] < a/4:
                    assert a*xs[0]*d <= a*a/4*d
            cases += 1
    assert coefficient_list(1, [Q(0), Q(1, 2)]) == [0,0,0,Q(1, 4),0,Q(3, 4)]
    assert trends
    print('quartet lists with parity', cases, 'strict heat drops', trends)

def local():
    # Atomic slot intensities, exact translated layer-cake and cap.
    cases = 0
    for loc in product(range(5), repeat=5):
        trans = [tuple(int((x-j) % 5 < 2) for x in loc) for j in range(5)]
        weights = (11, 5, 5, 2, 0)
        target = sum(w*min(1, Q((i+1)*2, 5)) for i,w in
                     enumerate([u-v for u,v in zip(weights, weights[1:]+(0,))]))
        for hit in trans:
            assert max((x*w for x,w in zip(hit, weights))) <= sum(
                (u-v)*min(1, sum(hit[:i+1])) for i,(u,v) in
                enumerate(zip(weights, weights[1:]+(0,))))
        mean = Q(sum(max((x*w for x,w in zip(hit, weights))) for hit in trans), 5)
        assert mean <= target == Q(2,5)*sum(weights[:2])+Q(1,5)*weights[2]
        assert mean**2 <= Q(2,5)*sum(x*x for x in weights)
        cases += 1
    print('translated slot arrays', cases)


def chirality():
    import sympy as sp
    r = sp.symbols('r', positive=True)
    I = sp.eye(2)
    J = sp.Matrix([[0, 1], [-1, 0]])
    C = sp.diag(J, J)
    D = I.row_join(sp.I*r*I).col_join((sp.I*r*I).row_join(I))/(1+r*r)
    assert (C*D).T == -C*D
    assert sp.simplify(D+D.H-2*D.H*D) == sp.zeros(4)
    inv = sp.simplify((C*D).inv())
    assert inv[:2,:2] == inv[2:,2:] == J.inv()
    assert inv[:2,2:] == sp.I*r*J
    assert D.det().factor() == 1/(1+r*r)**2
    print('chiral contact and divergent opposite block checked symbolically')


if __name__ == '__main__':
    singular()
    local()
    chirality()
