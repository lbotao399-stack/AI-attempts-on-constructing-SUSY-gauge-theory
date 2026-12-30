"""Independent side-two Taylor test for the actual rank-four regularization.

No numerical derivatives, spectral cutoffs or assumption of the proposed
small matrix coefficient. It is compared only after solving the polar
equations in position space. This diagnostic is separate from Lean.
"""
import json
from itertools import product
from pathlib import Path
import runpy
import sympy as s

common = runpy.run_path(str(Path(__file__).with_name('check.py')))
gamma = common['gammas']
I, kron = s.eye, s.kronecker_product


def clean(A):
    return A.applyfunc(lambda t: s.expand(t).simplify())


def verify(A, B, stage):
    diff = clean(A-B)
    if diff != s.zeros(*diff.shape):
        raise ValueError((stage, diff))


def test(L, a, b, handed=1):
    # At N=2 the two active colors x,z have periodic R shifts, hence
    # the constant-transverse subspace reduces the entire family.
    ell = len(L)
    sites = list(product((0, 1), repeat=ell))
    sites_n, dim = len(sites), 4*len(sites)
    E = I(2*dim)
    # Order colors x,z then longitudinal sites and spin. The y color
    # decouples. The x wrap along each longitudinal axis is AP.
    shifts = []
    for j, mu in enumerate(L):
        ap, per = s.zeros(sites_n), s.zeros(sites_n)
        for q, x in enumerate(sites):
            other = sites.index(tuple(t ^ (i == j) for i, t in enumerate(x)))
            ap[q, other], per[q, other] = (-1)**x[j], 1
        shifts.append((mu, kron(s.diag(ap, per), I(4))))
    J = s.Matrix([[0, 1], [-1, 0]])
    # Direct Taylor coefficients of the positive hops through order 2.
    zero = s.zeros(2*dim)
    A = [-E, zero, zero]
    for mu, T in shifts:
        G = kron(I(2*sites_n), gamma[mu])
        A[0] = A[0] + E - (T+T.H)/2 + G*(T-T.H)/2
    for mu, profile in [(a, s.cos), (b, lambda x: handed*s.sin(x))]:
        F = s.diag(*[profile(s.pi*sum(x)/2) for x in sites])
        V = kron(J, F, I(4))
        G = kron(I(2*sites_n), gamma[mu])
        for k, T in [(1, V), (2, V*V/2)]:
            A[k] = A[k] - (T+T.H)/2 + G*(T-T.H)/2

    # P selects the normalized uniform z wave. Q selects the *entire*
    # x subspace. Other longitudinal z waves do not couple to P at
    # first order and so cannot contribute to this second derivative.
    P = s.zeros(dim, 4).col_join(kron(s.ones(sites_n, 1)/s.sqrt(sites_n), I(4)))
    Q = E[:, :dim]
    verify(P.H*P, I(4), "oriented isometry")
    verify(A[0]*P, -P, "right zero")
    verify(A[0].H*P, -P, "left zero")
    B = Q.H*A[0]*Q
    verify(A[0]*Q, Q*B, "x block invariant")
    verify(A[0].H*Q, Q*B.H, "x block reducing")
    w = ell-1
    r = s.sqrt(w*w+ell)
    verify(B.H*B, r**2*I(dim), "positive root on x")
    Y, Z = Q.H*A[1]*P, P.H*A[1]*Q
    verify(A[1]*P, Q*Y, "first-order column exhausted")
    verify(A[1].H*P, Q*Z.H, "first-order row exhausted")

    # R(t)^2=A(t)^* A(t), A(t)=U(t)R(t). The Taylor coefficients are
    # ordinary powers of t. The positive roots at order zero are 1 and r.
    W1 = A[0].H*A[1] + A[1].H*A[0]
    W2 = A[0].H*A[2] + A[1].H*A[1] + A[2].H*A[0]
    verify(P.H*W1*P, s.zeros(4), "first root correction on P")
    R1 = clean(Q.H*W1*P/(1+r))
    R2 = clean((P.H*W2*P - R1.H*R1)/2)
    U1qp = clean(Y-B*R1/r)
    U1pq = clean((Z+R1.H)/r)
    U2pp = clean(P.H*A[2]*P + R2 - U1pq*R1)
    Dqx = (I(dim)+B/r)/2
    inv = clean(I(dim)-(B-w*I(dim))/(r+w))
    verify(Dqx*inv, I(dim), "x inverse")
    # Invert D+PP* order by order and retain the compressed (P,P) entry.
    # The flat regularized inverse acts by 1 on P and by inv on Q.
    coeff = clean(U2pp/2 - U1pq*inv*U1qp/4)
    G = sum((gamma[mu] for mu in L), s.zeros(4))
    expected = handed*(1+2/(r+w))*G*gamma[a]*gamma[b]/(2*(1+r)**2)
    verify(coeff, expected, "comparison with CutSpin")
    if s.simplify(coeff.det()) == 0:
        raise ValueError("singular compression")
    i, j = next((i,j) for i, j in product(range(4), repeat=2) if coeff[i,j] != 0)
    return i, j, str(coeff[i,j])


if __name__ == '__main__':
    # The ordering is exactly the deterministic choice in CutLabels.
    cases = [((0,), 1, 2), ((1,2), 0, 3), ((1,3), 0, 2), ((1,), 0, 2),
             ((2,3), 0, 1), ((2,), 0, 1), ((3,), 0, 1)]
    result = {}
    for L, a, b in cases:
        label = ''.join(str(int((i in L) != (j in L))) for i,j in common['planes'])
        result[label] = test(L, a, b)
    if len(result) != 7:
        raise AssertionError("cut coverage")
    test(*cases[1], handed=-1)
    print(json.dumps(dict(side=2, entry_i_j_t2=result, reversed_sine_checked=True),
                     sort_keys=True, indent=2))
