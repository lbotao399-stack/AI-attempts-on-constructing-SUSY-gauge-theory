# Independent review of the joint Wilson–Majorana reflection proof

Reviewer: symmetry-restoration agent, 2026-11-23.

Reviewed the frozen `wilson_majorana_reflection.md` and
independently ran `verify_wilson_majorana_reflection.py`.
The replay passes. It computes the full sixteen-by-sixteen reflection
Gram matrix on the positive-half exterior algebra in its eight-generator
example and verifies an exact factorization into positive rank-one
squares. Its rank is four and its partition function is one. This is a
Majorana calculation, not a deduction from a Dirac determinant.

## Reflection signs and the positive cone

Independently checked the four Clifford-direction identities, the
onsite quadratic form, and the cross-plane sign. The matrix
$-C\gamma_0$ is symmetric and unitary, so the antilinear
order-reversing reflection squares to the identity on the generators
and hence on the exterior algebra.

The two directed Wilson hoppings combine to

$$
-S_{\rm cross}=\kappa\chi(0)^TC(1-\gamma_0)\chi(1).
$$

For the stated crossing column, antilinearity initially gives the
Hermitian product of its coefficient matrix with itself. Since
$1-\gamma_0$ is Hermitian, this is exactly its square, which is
$2(1-\gamma_0)$. Moreover
$(-C\gamma_0)^T(1-\gamma_0)=C(1-\gamma_0)$.
The reflected-square decomposition therefore has the correct positive
coefficient for the negative-action convention.

There are two sign changes in multiplying reflected squares of odd
polynomials: exchanging the halves and reversing the order under the
reflection. They cancel, giving the displayed cone product identity.
The half-slab has a multiple of twelve generators; its complete
order-reversal sign is positive and the reflection determinant is one.
Thus the positive bare cone orientation agrees with the positive
zero-hopping Pfaffian orientation on an even slab. Odd and even
insertion parts decouple because their cross terms have odd total
Grassmann degree.

## Gauge coupling and normalization

Temporal gauge is legitimate on the open chains for the stated
gauge-invariant insertion algebra. At fixed temporal links, the
recursive site changes preserve Haar measure on every spatial link and
have unit adjoint Berezin Jacobian. Gauge invariance identifies the
insertion with the same positive-time formula in the new variables.
The remaining normalized temporal-link integrals equal one. A
periodic temporal holonomy would obstruct this particular reduction,
which is why the open-boundary assumption must remain.

The crossing plaquette factors are positive sums of paired matrix
coefficients precisely because their character coefficients are
nonnegative. The absolute convergence stated for the smooth gauge
weight justifies their integration term by term. The within-half gauge
weight and finite Grassmann exponential have the required reflected
factorization. These facts prove the joint inequality, including the
gauge coupling; positivity of a Pfaffian is not being used as a
replacement for that argument.

Finally, the open temporal covariant adjacency is unitarily equivalent
to a path adjacency. The three spatial adjacencies have upper bound
six, giving the claimed strictly positive Hermitian-part bound for
$0\le\kappa\le1/8$. A lower Hermitian-part bound is a lower
singular-value bound. Gamma-five Hermiticity and continuation from zero
hopping keep the determinant real positive; the real Pfaffian ratio
then remains positive and has the claimed power-six-per-site lower
bound. The smooth gauge weight is positive on an open neighborhood of
the identity, so the gauge normalization is strictly positive.

**Conclusion:** no blocking gap found in the finite-volume joint
link-reflection theorem as stated. It requires the specified open
time slab, nonnegative hopping parameter, and gauge-invariant
positive-time observables. Strict normalization is proved in the
stated range. Exact chiral symmetry, an interacting critical mass,
infinite-volume/continuum limits, supersymmetry Ward identities, and a
one-step transfer theorem are correctly left outside this result.
