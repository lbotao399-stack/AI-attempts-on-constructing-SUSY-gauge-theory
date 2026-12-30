"""Exact finite checks for the two transverse rotations. Python 3 and SymPy."""
from itertools import combinations, product
import sympy as s

i = s.I
E, Z = s.eye(4), s.zeros(4)

# Euclidean Clifford basis via the two-spin Pauli tensor product.
pauli = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -i], [i, 0]]), s.diag(1, -1))
g = [s.kronecker_product(pauli[1], p) for p in pauli]
g.append(s.kronecker_product(pauli[0], s.eye(2)))
for j in range(4):
    assert g[j].H == g[j]
    for h in range(4):
        assert g[j]*g[h] + g[h]*g[j] == (2*E if j == h else Z)


def cut_sides():
    """J wraps in T, I wraps in its complement S. One representative per cut."""
    for m in (1, 2):
        for T in combinations(range(4), m):
            if m == 2 and 0 not in T:
                continue
            yield T, tuple(j for j in range(4) if j not in T)


def wilson_columns(T, S):
    """N=2. Apply X₀,X₁,X₂ from both orientations on the full spin-color lattice.

    Columns are four-spin matrices indexed by input and output site-color modes.
    Q modes are ±π/2 on T and 0 on S. The test keeps both oriented hops even
    when the two endpoints are the same site. Equal norms omit a common 1/4.
    """
    mu, nu = S[:2]
    sites = list(product((0, 1), repeat=4))
    G = sum((g[j] for j in T), Z)
    A = {e: (g[mu] - e*i*g[nu])/2 for e in (+1, -1)}
    # Rotation generator chosen so that K maps to J and J maps to -K.
    R = s.Matrix([[0, 0, 0], [0, 0, 1], [0, -1, 0]])
    colors = [s.eye(3)[:, c] for c in range(3)]
    scalar = {x: i**sum(x[j] for j in T) for x in sites}
    states = {(x, 0): colors[2] for x in sites}
    states.update({(x, e): colors[1]*scalar[x]**e for x in sites for e in (+1, -1)})
    # Coefficients of the outgoing signed adjoint link through order two.
    hops = {}
    for x in sites:
        for j in range(4):
            base = s.eye(3) if not x[j] else (
                s.diag(1, -1, 1) if j in T else s.diag(-1, 1, 1))
            a = {mu: s.re(scalar[x]), nu: s.im(scalar[x])}.get(j, 0)
            hops[x, j] = (base, a*R*base, a*a*R*R*base/2)
    for x in sites:
        for e in (0, +1, -1):
            # The full X₂ and X₁ need only be applied on P.
            out = [[-q*E for q in states[x, e]], [Z, Z, Z], [Z, Z, Z]]
            for j in range(4):
                y = tuple((1-z if h == j else z) for h, z in enumerate(x))
                for n in range(1 if e else 3):
                    forward = hops[x, j][n]*states[y, e]
                    reverse = hops[y, j][n].H*states[y, e]
                    for d in range(3):
                        out[n][d] += ((forward[d] + reverse[d])*(-E)
                                      + (forward[d] - reverse[d])*g[j])/2
                        if n == 0:
                            out[n][d] += states[x, e][d]*E
            if e:
                assert out[0][0] == Z and out[0][2] == Z
                assert (out[0][1] - scalar[x]**e*((len(T)-1)*E + e*i*G)).expand() == Z
            else:
                assert out[0] == [Z, Z, -E]
                assert out[2] == [Z, Z, E/2]
                assert out[1] == [Z, (scalar[x]*A[1] + A[-1]/scalar[x]).expand(), Z]
    # The first derivative in the reverse block is determined by skewness
    # on the common transverse-zero space, also checked on the P row here.
    for e in (+1, -1):
        back = Z
        for x in sites:
            for j in (mu, nu):
                y = tuple((1-z if h == j else z) for h, z in enumerate(x))
                forward = (hops[x, j][1]*states[y, e])[2]
                reverse = (hops[y, j][1].H*states[y, e])[2]
                back += (-(forward + reverse)*E + (forward - reverse)*g[j])/2
        assert (back/16 + A[e].H).expand() == Z


def polar_schur(m):
    """Independent formal power series calculation at generic b,s,r.
    The only scalar reduction used is r²=b²+m s². No floating-point tests.
    """
    b, a, r = s.symbols("b a r", real=True)
    relation = s.Poly(r*r-b*b-m*a*a, r, b, a)

    def eq(left, right):
        for v in left - right:
            num, _ = s.together(v).as_numer_denom()
            assert s.Poly(s.expand(num), r, b, a, extension=i).rem(relation).is_zero

    # Test one representative of each orbit. μ and ν are transverse.
    G = sum((g[j] for j in range(m)), Z)*a
    mu, nu = 2, 3
    # Constant contribution from (X₀†X₂ + X₂†X₀)/2.
    R2pp = -E/2
    V2cross = Z
    mix = Z
    for e in (1, -1):
        Y = b*E + e*i*G
        eq(Y.H*Y, r*r*E)
        U = Y/r
        inv = (E - e*i*G/(r+b))/2
        eq((E+U)*inv, E)
        Bqp = (g[mu] - e*i*g[nu])/2
        Bpq = -Bqp.H
        # R² = X†X; VR = X. R₀(P)=1, R₀(Q)=r.
        R1qp = (Y.H*Bqp - Bpq.H)/(1+r)
        V1qp = Bqp - U*R1qp
        V1pq = (Bpq + R1qp.H)/r
        R2pp += (Bqp.H*Bqp - R1qp.H*R1qp)/2
        V2cross += V1pq*R1qp
        mix += V1pq*inv*V1qp
    # D=(1+V)/2. Only the analytic Q block is inverted.
    S2 = (E/2 + R2pp - V2cross - mix)/2
    triple = g[nu]*G*g[mu]
    eq(triple.H*triple, m*a*a*E)
    eq(S2, (1+2/(r+b))*triple/(2*(1+r)**2))


if __name__ == "__main__":
    cases = list(cut_sides())
    assert len(cases) == 7
    for T, S in cases:
        wilson_columns(T, S)
    print("N=2 direct signed Wilson columns through second order: 7/7 cuts")
    for m in (1, 2):
        polar_schur(m)
    print("Generic polar and half-overlap Schur coefficient modulo r²=b²+m a²: m=1,2")
