"""Exact local algebra for Coercivity.md. Run python3 -I -B with SymPy."""
from fractions import Fraction as F
from itertools import product
from math import comb

import sympy as sp

I = sp.I
kron = sp.kronecker_product
eye, zeros, Matrix = sp.eye, sp.zeros, sp.Matrix
pauli = [Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), sp.diag(1, -1)]
# Weyl blocks of one Euclidean Clifford representation.
weyl = [eye(2)] + [I*g for g in pauli]
gamma = [zeros(2).row_join(v).col_join(v.H.row_join(zeros(2))) for v in weyl]
cross = [Matrix.hstack(*(eye(3)[:,a].cross(eye(3)[:,b]) for b in range(3)))
         for a in range(3)]
spin_j = Matrix([[0, 1], [-1, 0]])
J = kron(spin_j, eye(3))
rot = Matrix([[3, -4, 0], [4, 3, 0], [0, 0, 5]])/5


def check_weyl():
    for mu, nu in product(range(4), repeat=2):
        assert gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu] == 2*int(mu == nu)*eye(4)
        assert (weyl[mu].H*weyl[nu]).trace() == 2*int(mu == nu)
    for w in weyl:
        assert spin_j*w.conjugate() == w*spin_j
    for a, b in product(range(3), repeat=2):
        assert -I*(pauli[a]*pauli[b]-pauli[b]*pauli[a])/2 == sum(
            (cross[a][c,b]*pauli[c] for c in range(3)), zeros(2))
    for a, b, c, d in product(range(3), repeat=4):
        assert sum(X[a,b]*X[c,d] for X in cross) == (
            int(a == c and b == d)-int(a == d and b == c))


def paired(seed):
    v = Matrix([(seed+j+1) % 5 + I*((seed*j+1) % 7) for j in range(6)])
    return Matrix.hstack(v, J*v.conjugate())


def color(a):
    g = a[:3,:]*a[:3,:].H + a[3:,:]*a[3:,:].H
    g = g.expand()
    assert g == g.T and g == g.conjugate()
    return g


def check_grams():
    mats = [paired(1), paired(4), paired(1).row_join(paired(2)),
            eye(6)[:,0].row_join(eye(6)[:,3]), zeros(6,2)]
    # Include rank one common color, mismatched profiles, either tall orientation.
    count = 0
    for u,z in product(mats, repeat=2):
        if min(u.cols, z.cols) != 2:
            continue
        g,h = color(u), color(z)
        lhs = 0
        for mu,w in enumerate(weyl):
            o = rot**mu * (-1)**mu
            for j in cross:
                v = (z.H * kron(w, o*j*o.T) * u).expand()
                lhs += (v.H*v).trace().expand()
        rhs = 2*(g.trace()*h.trace()-(g*h).trace())
        assert lhs == rhs
        count += 1
    return count


def check_hops():
    # Upper-right chiral blocks of the signed forward and inverse hops.
    for sign,ga,j in product((1,-1),gamma,cross):
        o = sign*rot
        assert o*o.T == eye(3)
        fwd = kron(-(eye(4)-ga)/2,o*j)
        rev = kron(-(eye(4)+ga)/2,-j*o.T)
        w = ga[:2,2:]
        assert fwd[:6,6:] == kron(w,o*j)/2
        assert rev[:6,6:] == kron(w,j*o.T)/2
        left = fwd[:6,6:]*kron(eye(2),o.T)+kron(eye(2),o)*rev[:6,6:]
        assert left == kron(w,o*j*o.T)


def check_projection():
    # Exact divided difference, commutator sign and expansion with its exact tail.
    x,y = sp.symbols("x y", positive=True)
    # Wilson eigenvalues x and -y, positive to negative block.
    p = 1/(x+y)
    assert sp.cancel(1 - (x-1)*p + (1-y)*p - 2*p) == 0
    for u,v in product((F(3,4),F(1),F(9,4),F(7)), repeat=2):
        r = 1 - (u+v)/14
        z = F(0)
        for n in range(21):
            a = sum(comb(n,k)*(1-u/7)**k*(1-v/7)**(n-k)
                    for k in range(n+1))/2**n
            assert a == r**n
            z += a/14
            assert z + r**(n+1)/(u+v) == 1/(u+v)


def check_detuned():
    x,y,z = sp.symbols("x y z", real=True)
    g = Matrix([[x,y],[y,z]])
    j = cross[2][:2,:2]
    assert j*g*j.T == sp.trace(g)*eye(2)-g
    assert sp.trace(g*j*g*j.T).expand() == 2*g.det()
    assert (sp.trace(g)**2-4*g.det()-(x-z)**2-4*y*y).expand() == 0
    for sign in (-1,1):
        assert j*Matrix([1,-I*sign]) == I*sign*Matrix([1,-I*sign])
        s,c = sp.Rational(3,5),sp.Rational(4,5)
        a = sum(weyl,zeros(2))/2
        b = I*sign*s*c*a
        p = (s*s*eye(2)).row_join(b).col_join(b.H.row_join(c*c*eye(2)))
        assert (p*p-p).expand() == zeros(4)
        u = (I*sign*s*a).col_join(c*eye(2))
        assert (p*u-u).expand() == zeros(4,2)
        assert u[:2,:]/s == I*sign*a*u[2:,:]/c


def check_threshold():
    # q^p = d^(p+1)/(a b R^p), taking c_p=1.
    count = 0
    for p,t,d,a,b,r in product((1,2,3,5), (F(1,9), F(1,4)),
                               (F(0),F(1,5),F(1,2)), (F(1,2),F(1)),
                               (F(1,2),F(1)), (F(1),F(2),F(5))):
        assert (d**(p+1)/(a*b*r**p) < t**p) == (d**(p+1) < a*b*(t*r)**p)
        count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_weyl()
    check_hops()
    print("Weyl and adjoint completeness, 24 signed hop pairs passed")
    print("Color Gram comparisons", check_grams())
    check_projection()
    print("Projection sign, 16 spectral pairs through order 20 passed")
    print("Opening threshold comparisons", check_threshold())
    check_detuned()
    print("Detuned Wilson lines and color quarter turn passed")


if __name__ == "__main__":
    main()
