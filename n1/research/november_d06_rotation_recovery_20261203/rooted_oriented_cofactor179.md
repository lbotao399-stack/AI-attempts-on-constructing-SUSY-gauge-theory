# R179: a true rooted two-mark derivative of the original clipped Wilson cofactor

D06 Issue #300 / evidence PR #303; operator Renko6626,
native ChatGPT Astra. Exact parent
`3bc0fbff137fcfe8817476c84117c9193e52ffab`, live main
`4e13758411b0e111875feb77b2c05c567aabdb09`.
Frozen D06 acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Original Wilson–Majorana, spatial P/temporal AP, full original
signed partition Z. Uses [R172](oriented_soft_differential172.md),
[R173](fixed_mass_link_flow173.md), [R174](polynomial_orbit_weights174.md),
[R175](static_thermal_sign175.md), [R176](sharp_clipping_uv176.md)
and the [R178](e14_covariant_hodge178.md) actual cofactor invoice.
This is a fixed-mass one-link orbit estimate and finite two-mark
rooted derivative, not the physical summed angular source or its
strict all-AP held heat.

**Result.** A genuine local Wilson cofactor differentiated in
another genuine link direction has a normalized, source-weighted
one-link estimate of order `(v+m_*+N_min^-2)/u²` times its
clipped weight, up to the explicit polynomial-degree factor.
There is no inverse v. Its disappearance has two different
reasons: the repeat of a single Kramers pair cancels
algebraically; the remaining derivative of the soft filter
has bounded variation on the actual link orbit. The rooted
factor controls only the specified two finite rows; the
signed comparison margin `B_u=Z^sharp_u/Z` and physical
summation are not replaced by estimates here.

## 1. Exact repeated-pair cancellation with no singular inverse

Let `H=γ5D_W` and P its true oriented Pfaffian with the original
fixed skew charge form `-Cγ5` as in R175. In a charge-compatible
orthonormal paired eigenframe, each signed λ_i occurs twice
(`i=1,...,6V`). The oriented products
```
 P_i = P/λ_i,   P_ij=P/(λ_i λ_j) for i≠j
```
mean the actual signed products over complementary pairs.
They are defined at zero eigenvalues *without division*: choose
the fixed oriented charge basis and use its Pfaffian factor
times the product of all nondeleted λ's. In particular both
zeros of a repeated pair may not be treated as independent
singular factors in P. A charge-compatible selfadjoint tangent
J has its every diagonal Kramers block equal to a real scalar
`j_i I_2`. For a second test K, put `k_i=Tr K_ii/2`; K
may be complex and need not introduce a new matrix path.

Let `f=f_v` be either the original even smooth rational score
of R172 or the fixed-order corrected one of R176, viewed as a
function of the real signed eigenvalue. Write
`C_v(H)=(P H^(-1)) f_v(H)`, with the original polynomial
adjugate for the first factor and no inverse at zeros.
Scale `f_v(z)=f_1(z/v)` with all rational orders fixed.
For some exponent p>1,
```
 |f_v(z)| + |z f'_v(z)| ≤ C w_v(z),
 w_v(z)=min(1,(v/|z|)^p),   w_v(0)=1,
 ∫ (|z|+b)|f'_v(z)| dz ≤ C (v+b)  (b≥0).
```
For the two stated families this follows from smooth rationality
at zero and the explicit R172/R176 rational degree at infinity,
with p=2ell or 2ell(K_order+1), respectively.

At an invertible H differentiate the product C using the spectral
divided difference for g(z)=f_v(z)/z. For off-diagonal Kramers
blocks and for the diagonal block, respectively, the exact formulas
are
```
 (dC_v[J])_ij = P_ij B_v(λ_i,λ_j) J_ij,     i≠j,
 B_v(x,y) = (y f_v(x)−x f_v(y))/(x−y),
 (dC_v[J])_ii  =
     [ Σ_(j≠i) P_ij f_v(λ_i) j_j + P_i f'_v(λ_i) j_i ] I_2.
```
Indeed the term P_i f_v(λ_i) j_i/λ_i from dP cancels the
same inverse-square derivative of P H^(-1) exactly. Equivalently,
differentiate the actual paired product before dividing.
Define `B_v(x,x)=x f'_v(x)−f_v(x)`; equivalently
`B_v(x,y)=y f_v[x,y]−f_v(y)`, which is continuous on
all the real square. Shift the *algebraic* H by εI in the same
fixed paired frame, avoiding its finitely many zero levels, then
let ε→0. Pfaffian adjugate times rational f is a smooth matrix
function on the charge-compatible Hermitian space, so this proves
the same formulas at every original singular field and every
degeneracy, without claiming εI is an original mass deformation.

There is the useful suppression
```
 |B_v(x,y)| ≤ C (w_v(x)+w_v(y)).
```
For opposite sign or disparate moduli use the two terms in the
numerator and that the larger modulus is at most a fixed multiple
of |x−y|. For same-sign comparable moduli use the divided
difference expression and the derivative bound through the segment.
The equal-energy diagonal prescription and zeros also satisfy it.

## 2. Actual Wilson root weights, including the finite torus zero mode

Take comparable periods, each at least two. Let `m_* = sup_x |m_x|`
for a fixed real original mass profile, and put
`b_0=m_*+N_min^-2`. Let W be the positive spin-scalar
covariant Wilson Laplacian part of D, so Re D=W+m.
For the actual spectral projection of H,
```
 Π_s (W+N_min^-2) Π_s ≤ (s+b_0)Π_s
```
as a form. Indeed for a spinor ψ in that spectral subspace
`Re〈ψ,Dψ〉≤||ψ|| ||Hψ||≤s||ψ||²`.
For any single site the scalar periodic hopping heat kernel
dominates the diagonal of the covariant inverse in this form,
by the expansion of the unitary hop products (original real
spin seam gives norm-one signs). Its normalized Fourier diagonal
is bounded uniformly in four dimensions: at zero momentum the
contribution is `N_min²/V`, and other shells are bounded by
the sum of inverse squared free lattice frequencies divided
by V. Consequently on any fixed-cardinality support patch Q,
with E_Q the coordinate inclusion,
```
 Tr(E_Q* Π_s E_Q) ≤ C_Q (s+b_0),
 Tr(E_Q* w_v(H) E_Q) ≤ C_Q (v+b_0).
```
The first inequality follows by factoring E_Q with
`(W+N_min^-2)^(-1/2)` and the form bound, then taking
Hilbert–Schmidt norms. For the second, split at v and then at
dyadic radii 2^k v; p>1 makes the sum converge. This introduces
no soft-rank estimate on the whole field and no global plaquette
smallness.

In the first derivative let J and K be actual bounded finite
rows supported on such fixed-cardinality patches (they can be
far apart). Multipliers and support placements can be gauge
dependent subject to the stated bounded norms. All constants
below are proportional to their row norm bounds, and depend
on the fixed support sizes. With `M_u=∏max(|λ_i|,u)` we have
`|P_ij|/M_u≤u^-2`, `|P_i|/M_u≤u^-1`.
For the nonrepeated diagonal sum in (1/2)Tr K dC use
`Σ|j_j|≤||J||_1/2` and the rooted factor for
`Σ_i |f_v(λ_i) k_i|`. For the crossed sum at a fixed i,
```
 Σ_j |Tr(K_ji J_ij)| ≤ ||K Π_i||_HS ||Π_i J||_HS.
```
After multiplying by w_i and Cauchy–Schwarz in i, each
weighted squared HS sum is controlled by the appropriate
root `Tr(E_Q* w_v(H) E_Q)`. For w_j interchange the roles
of the indices. Thus both nonrepeated parts cost pointwise
`C M_u(v+b_0)/u²`. The same finite trace argument for
an undifferentiated first cofactor gives
```
 |Tr(C_v K)|/2 ≤ C M_u (v+b_0)/u.
```
The remaining diagonal filter term is the one that cannot
be priced pointwise without a scale-v derivative loss.

## 3. The actual held orbit removes the filter derivative scale

Fix one stored link e, its exterior, a unit Lie generator X
constant on that held fiber, and `J=XH` (the literal hopping
derivative). Take `0<v≤u/4, u≤1`. This section does **not**
assert the same coarea property for an unrelated tangent J.
Let K be a uniformly bounded finite-support row at each field,
with arbitrary dependence on the tested link. Let p(U_e) be
any scalar trigonometric polynomial of half-angle degree d at
that exterior; the fixed true signed-centered qpoly product
and finite polynomial source coefficients qualify with their
actual degrees.

For almost every t of `U_e(t)=exp(tX)U_e` choose the Kramers
basis diagonalizing the derivative within coincident eigenspaces.
The diagonal j_i are now the ordered signed spectral velocities
a.e.; permanent degenerate branches can use their analytic
splitting. The rooted bound gives `|k_i|≤C(|λ_i|+b_0)`.
The unestimated diagonal block divided by M_u is consequently
bounded by
```
 (C/u) Σ_i (|λ_i|+b_0)|f'_v(λ_i)| |λ'_i|.
```
At fixed exterior, R173's actual Wilson hop difference has
fixed range dimension ≤8 and Laurent degree 1. At a.e. target
level z the characteristic is nonzero Laurent of exponents
[-8,8]; on a short arc ≤16 level crossings counted with
multiplicity. The one-dimensional area formula and
`∫ (|z|+b_0)|f'_v(z)| dz≤C(v+b_0)` therefore price this
sum on each arc by `C(v+b_0)/u`, including orbits with
persistent exact zero. The latter have zero velocity of that
branch, not nonexistent derivatives of other cofactor terms.

Take arc radius h=u/4. R173 transports the true gauge Boltzmann
weight by at most exp(Cβu) and M_u by exp(C); Haar shifts
produce division by h. R174 replaces the short-arc supremum of
|p| by its local integral at cost `C(d+1)² exp(C d u²)`
and shifting once again returns the exact same weighted sharp
integral. Adding the two pointwise terms proves
```
 ∫ dU_e e^(-βE_g) |p| |Tr[K X C_v(H)]|/2
 ≤ C (d+1)² exp(C(βu+d u²)) (v+b_0)/u²
        ∫ dU_e e^(-βE_g) M_u |p|.
```
Here X hits the matrix C_v alone. All row norm constants are
as in §2, in particular `XH` has bounded support and norm
independent of V. No phase assumption or division by a signed
fiber integral was used. Held spectators can multiply both
sides and then be integrated. In original signed units divide
by the original positive thermal partition Z and keep
`B_u=Z^sharp_u/Z` multiplying the actual sharp average.
This is a bounded result even if B_u happens to be large;
it does not show B_u is O(1).

## 4. Precise extent of the R178 cofactor payment

In the complete R178 `div(A Xi)` terms the deterministic
scalar `ktilde_ρ(x_e−x_j)` bounds the actual geometry coefficient
for derivative e and root j. Each `Xi_j` has a genuine
finite Wilson hopping row tested against C_v times the fixed
polynomial scalar source pair and the prescribed local profile.
With the geometry derivative paid separately as in R178,
apply §3 to `X_e C_v` **before** integrating the held e link
against any fixed exterior information. The row-change term
`X_e K_j`, when present, is local and pays the first-cofactor
rate of §2 with its own norm. Product differentiation also keeps
both actual source derivatives as their own test weights, with the
same first-cofactor rate. This is not a cancellation of those
contacts or an identification of this static path with the
strict all-AP transported heat. If a chosen tested coefficient
is not polynomial, the short-orbit supremum must really be
carried (do not silently substitute (2) of R174).
The physical `Σ_(e,j) ktilde_ρ …` absolute source-weight norm
is still unpaid, as are the sharp-to-signed comparison and
the sharp/covariance of the held means. No covariance closure,
limiting momentum estimate or route-level obstruction follows.
