"""Exact finite checks of the orbit, opening, rank and color calculations."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import factorial
import sympy as s


def threshold():
    runs = 0
    for n in range(1, 8):
        for x in product(range(4), repeat=n):
            m = [max(sum(x[i:j])//(j-i) for j in range(i+1, n+1)) for i in range(n)]
            assert sum(t*t for t in m) <= 4*sum(t*t for t in x)
            for l in range(1, 5):
                bank = 0
                for a, b in reversed(list(zip(x, m))):
                    assert (l <= b) == (l <= a+bank)
                    bank = max(0, a+bank-l)
                assert bank <= sum(a-l for a, b in zip(x, m) if b >= l)
            runs += 1
    return runs


def schur():
    # Real subfamily of quaternionic matrices. Every entry tensors I_2.
    # det(F^T F) of the real rectangle is its *complex* column volume.
    t = s.Symbol('t', real=True)
    shock = s.Symbol('shock', positive=True)
    cases = 0
    for h, slope, offset in product(range(2), [-1, 0, 1], [0, 1]):
        y0 = s.Matrix([offset+slope*t] + [t**2]*h)
        b = s.Matrix([[t*(i+1), 0] for i in range(h+1)])
        c = s.Matrix([t, 0])
        # Spectator inverse tends to infinity even though the marked
        # Schur series has a uniform radius.
        g = s.diag(1+t, shock)
        f = y0.row_join(b).col_join(c.row_join(g))
        y = y0-b*g.inv()*c
        assert all(s.simplify(z) == 0 for z in
                   (y.diff(t).subs(t, 0)-s.Matrix([slope]+[0]*h)))
        assert s.simplify(y[0].diff(t, 2).subs(t, 0)/2) == -1
        assert shock not in y.free_symbols
        volume = (f.T*f).det()
        floor = g.det()**2*(y.T*y)[0]
        # Cauchy-Binet remainder from the two top rows, if present.
        rem = shock**2*f[:2, :2].det()**2 if h else 0
        assert s.simplify(volume-floor-rem) == 0
        for eps in [-1, 1]:
            assert (g.det()/shock).subs(t, s.Rational(eps, 4)) >= s.Rational(1, 2)
        cases += 1
    return cases


def jet():
    # Hilbert-valued polynomial lower bound via scalar Gram. Check
    # the two exact power identities used to choose the adaptive time.
    A, R, y = s.symbols("A R y", positive=True)
    orders = 6
    for p in range(1, orders+1):
        for sign in [-1, 1]:
            def gram(i, j):
                k = int(i+j+1)
                return sign**(k-1)*(1-s.Rational(1, 2)**k)/k
            G = s.Matrix(p+1, p+1, gram)
            for m in range(1, p+2):
                assert G[:m, :m].det() > 0
        for j in range(1, p+1):
            q = y**s.Rational(p+1, p+1-j) / (A*R**p)**s.Rational(j, p+1-j)
            T = (q/y)**s.Rational(1, j)
            assert s.simplify(A*R**p*T**(p+1)/q) == 1
            assert s.simplify((R*T)**(p+1-j)/(y/(A*R**(j-1)))) == 1
    return orders


def prod(x):
    ans = Q(1)
    for a in x:
        ans *= a
    return ans


def ranks():
    # x=1/4 and u=lambda^(r/2). Avoid radicals by comparisons of squares.
    lam = Q(1, 4)
    fields = 0
    for h in [0, 1]:
        r = h+2
        u2 = lam**r
        for heights in combinations_with_replacement(
                [Q(0), Q(1, 1024), Q(1, 128), Q(1, 4), Q(1)], 6):
            sig = [Q(0)]*h+[z for v in heights for z in [v, v]]+[Q(1)]*h
            H = [prod(sig[j:]) for j in range(len(sig)+1)]
            assert H[h] == H[r]*sig[r-1]**2
            k = max([0]+[j for j in range(1, len(sig)+1)
                          if sig[j-1]**2*j**5 <= lam**2])
            if k == h+1:
                assert sig[r-1]**2*r**5 > lam**2
            if k == r:
                assert heights[1]**2*(r+1)**5 > lam**2
            for m in range(1, 6):
                idx = r+2*m
                v = heights[m]
                assert H[r] == H[idx]*prod(heights[1:m+1])**2
                assert H[r]**(m+1) <= (H[r]*v**2/u2)**m*(H[idx]*u2**m)
                # Verify the power of lambda in C3, without asymptotics.
                b2 = lam**(2*r)/factorial(r)**5
                bn2 = lam**(2*idx)/factorial(idx)**5
                assert b2*(u2**m)**2/bn2 == lam**(2*h*m)*Q(factorial(idx), factorial(r))**5
            fields += 1
    return fields


def flat():
    # Exact Pauli holonomies, AP spin characters, corrected commutators.
    I, J = s.Matrix([[0, -s.I], [-s.I, 0]]), s.Matrix([[0, -1], [1, 0]])
    basis = [I, J, I*J]
    axes = list(product(range(2), repeat=4))
    classes = set()
    for cut in axes:
        if len(set(cut)) == 1:
            continue
        W = [basis[i] for i in cut]
        b = {}
        for i, j in product(range(4), repeat=2):
            b[i, j] = int(cut[i] != cut[j])
            assert W[i]*W[j] == (-1)**b[i, j]*W[j]*W[i]
        periods = tuple(b[i, j] for i in range(4) for j in range(i+1, 4))
        assert (periods[0]*periods[5]-periods[1]*periods[4]+periods[2]*periods[3]) % 2 == 0
        classes.add(periods)
        combined = [[int((w*x*w.inv()*x).trace()/2) for w in W] for x in basis]
        assert all(t in (-1, 1) for row in combined for t in row)
        assert [i for i, row in enumerate(combined) if all(t == 1 for t in row)] == [2]
        for x, w in product(basis, W+[s.eye(2)]):
            dy = w*(x*basis[2]-basis[2]*x)*w.inv()
            assert (basis[2]*dy).trace() == 0
    assert len(classes) == 7
    return len(classes)


if __name__ == '__main__':
    assert __debug__
    print("PASS opening", "strings", threshold(), "Schur", schur(), "orders", jet(),
          "spectra", ranks(), "AP cuts", flat())
