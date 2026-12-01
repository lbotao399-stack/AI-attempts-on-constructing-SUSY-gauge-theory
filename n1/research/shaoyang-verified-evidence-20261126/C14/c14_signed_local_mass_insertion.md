# C14 signed mass: one actual same-denominator local insertion

**Scope.** The exact original compact Wilson–Majorana thermal regulator, a finite torus with antiperiodic fermion time, real mass $-1/2592\le m\le0$, and one dimensionless local real mass perturbation in the original Wilson diagonal. This is a bound for a signed thermal first derivative, not gauge-$L^1$ control of the source polynomial, not an assertion of pointwise Pfaffian positivity, and not conditional control at fixed retained links.

## Pinned input and identification

The [signed-mass transfer analysis, main 8a3955f7, equations (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L10-L74) gives $B_m=B_0+mI\succeq(1+m)I$ and the exact Fock density $F_B=S\,[\det B\,\Gamma(B^{-1})]S^*$, with $S$ independent of $B$ for changes of the diagonal mass. The [exact source map and canonical normalization, dca73e78 via source readback](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L18-L69) keep all original Majorana components. The original source may be introduced as a local diagonal perturbation before the same coherent integration. Keep canonical variables fixed (temporal coherent overlap one); then at the chosen slice $B_m\mapsto B_m+s\Pi_x$ and $A_{\rm can}$ is unchanged, since $A_{\rm can}$ consists of the spatial hopping differences. Here $\Pi_x$ projects onto the two coherent spin components times the three adjoint colors at site $x$; its rank is six. This gauge-invariant slice deformation commutes with the Gauss-law projection. No mass-dependent global normalization gets differentiated: $Z(s)$ is by definition the original Berezin partition integral with only the specified bare diagonal changed. Equivalently its source coefficient is the derivative of that exact polynomial with respect to this mass, fixing the normalization and sign of the inserted bilinear.

## Bound

Let $H=B_m^{-1/2}\Pi_x B_m^{-1/2}\succeq0$. The middle Fock factor has, on each particle-number sector, the fixed Hodge-dual representation of an exterior power of $B_m$ on holes (transpose/conjugation is immaterial for positive order). Indeed the eigenvalue of $\det B\,\Gamma(B^{-1})$ on a particle subset is the product over its complement. Equivariance under the unitary diagonalization yields the corresponding matrix identity in every basis. Freeze the congruence by $B_m^{1/2}$ and apply exterior powers to $I+sH$. On hole degree $r$ the derivative at zero has eigenvalues the subset sums of $r$ eigenvalues of $H$, hence lies between zero and $\operatorname{tr}(H)I$. Undo the fixed congruence and the $A_{\rm can}$ Fock factors to get
$$
  0\preceq \dot F\preceq
    \operatorname{tr}(B_m^{-1}\Pi_x) F
    \preceq \frac6{1+m}F.
$$
This holds pointwise in the spatial gauge configuration. Let $T=K^{1/2}vF K^{1/2}$ on the physical invariant Hilbert space as in the pinned comparison. Inserting the one deformed slice gives $Z(s)=\operatorname{Tr}(T(s)T^{N_t-1})$ in the same regulator, with the same gauge convolution and Wilson multiplier. This follows from the local coherent slice identity and cyclic transfer composition; it does **not** assert Loewner monotonicity of $T^{N_t}$. Positivity of $T^{N_t-1}$ and congruence give
$$
  0\le \left.\partial_s\log Z(s)\right|_{0}
   =\frac{\operatorname{Tr}(\dot T T^{N_t-1})}{\operatorname{Tr}(T^{N_t})}
   \le \frac6{1+m}\le \frac{15552}{2591}.
$$
Thus this particular signed gauge-invariant degree-two insertion has a cutoff- and volume-independent dimensionless bound in the stated bare window. It does not bound a continuum-rescaled point operator without the corresponding source scaling.

## What still has to be proved

The [same pinned note, equations (7) and (9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L96-L114) gives a charged trace bound with factor $(1-\delta)^{-6V}$ and identifies the actual degree-zero sign obligation [at lines 181–199](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L181-L199). Nonzero determinants on a restricted analytic chart fix the continuous Pfaffian orientation only there when it is connected to its positive reference; positivity of the integrated thermal trace alone does not fix the signs of the full compact Pfaffian. A first necessary inequality for the actual complete absolute-source norm is $\int e^{-S_W/g^2}|\mathrm{Pf}(CD_W)|\,dU\le C Z_m$, uniformly in the admissible cutoff/mass window. Equivalently the negative sign sector ordinary mass $Z_-$ must obey $2 Z_-\le(C-1) Z_m$. Neither the source-degree-two signed bound proved here nor the separate compact determinant gap supplies this inequality; a stronger measure-specific estimate is needed.

## Exact finite algebra check (not a Wilson measurement)

The noncommuting rank-one toy below tests the exterior derivative step on every hole degree. Use subsets in a fixed lexicographic basis and check every principal minor of both positive candidates with exact integers/rationals. It checks the matrix inequality, not the full cutoff transfer theorem.

```python
from fractions import Fraction as F
from itertools import combinations, permutations

def det(A):
    n = len(A)
    out = 0
    for p in permutations(range(n)):
        odd = sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        term = (-1)**odd
        for i in range(n):
            term *= A[i][p[i]]
        out += term
    return out

def sub(A, I, J):
    return [[A[i][j] for j in J] for i in I]

def exterior(A, r):
    inds = list(combinations(range(len(A)), r))
    return [[det(sub(A, I, J)) for J in inds] for I in inds]

def psd(A):
    n = len(A)
    return all(det(sub(A, I, I)) >= 0 for r in range(1, n + 1)
               for I in combinations(range(n), r))

B = [[3, 1, 0], [1, 4, 1], [0, 1, 3]]
E = [[4, 1, 0], [1, 4, 1], [0, 1, 3]]
rho = F(det(sub(B, (1, 2), (1, 2))), det(B))
assert B[0][1] != 0 and psd(B)
for r in range(4):
    A, AE = exterior(B, r), exterior(E, r)
    D = [[b-a for a, b in zip(x, y)] for x, y in zip(A, AE)]
    M = [[rho*a-d for a, d in zip(x, y)] for x, y in zip(A, D)]
    # Each minor is affine in s because the only varying entry is B_00.
    assert psd(D) and psd(M)
print(rho, 'all 4 hole degrees passed')
```

Observed: `11/30 all 4 hole degrees passed`.
