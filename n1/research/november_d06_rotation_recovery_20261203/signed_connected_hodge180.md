# R180: exact connected signed cofactor reduction with two rooted Hodge derivatives

D06 Issue #300 / evidence PR #303, operator Renko6626, native
ChatGPT Astra. Parent `9cfd37664c204c7290a9b4a4d459a78aa5ca2f60`,
observed main `27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c`,
frozen criterion `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Use the original thermal AP/P Wilson–Majorana, original signed
Z>0, actual R178 Hodge term, R179 cofactor, and real source
polynomials of the two actual scalar slots. No D06 grade,
route, or G change. The signed source integration idea is from
the native independent cofactor lane; rooted estimates are root's.

**Result.** The connected two-source orientation can be written
in the original signed Z without a clipping ratio. For the actual
Hodge cofactor derivative, two Haar integrations remove the
derivative of the smooth reciprocal; they leave the actual
geometry coefficient differentiated on both rooted links and an
explicit same-link contact. The two-ended geometry has the same
one-resolvent spatial price as before. The new formula does not
bound the remaining smooth signed source expectation or make
the full Hodge coefficient a fixed-width current.

## 1. A zero-safe signed source generating identity

Let `w=e^(-βE_g)`, H be the literal Hermitian Wilson matrix,
P the original oriented Pfaffian, and `C_v=(P H^(-1)) f_v(H)`
with its true adjugate at zeros. For the original and corrected
filters of R172/R176 put `b_v(x)=(1−f_v(x))/x`, extended
smoothly at x=0; b_v is rational, odd, and b_v(0)=0.
For the exact corresponding positive smooth comparison G_v,
```
 Y log G_v = (1/2) Tr[b_v(H) YH], 
 (1/2) Tr[C_v YH] = YP − P Y log G_v.                  (1)
```
The first is the true scalar logarithmic derivative per
paired singular value, and the second uses the original
polynomial Pfaffian derivative. Neither formula divides by P.

Keep two actual fixed scalar gauge words F_1,F_2, e.g. the
R179 qpoly readers; their original normalization is not
changed. With t=(t1,t2), let `w_t=w exp(Σt_i F_i)`,
`Z(t)=∫w_t P`, and use `E_t` for this signed normalized
functional. Finite-volume analyticity and Z(0)>0 give a
neighborhood of t=0 where the quotient is defined, without
any assertion of a uniform radius. Let Y be an actual smooth
gauge-link vector field independent of t, and D_Y be
`div_Haar Y−β YE_g`. Integrating (1) against w_t gives
```
 N_v(t) := [∫w_t Tr(C_v YH)/2]/Z(t)
    = −E_t[D_Y+Y log G_v+Σ t_i YF_i].
```
For a function independent of t, the mixed derivative of
E_t is its connected degree-three cumulant with F_1,F_2
(the exact algebra of the signed functional, not positivity).
Thus
```
 ∂_1∂_2 N_v(0) =
   −κ_P(D_Y+Y log G_v,F_1,F_2)
   −Cov_P(YF_1,F_2)−Cov_P(F_1,YF_2).                  (2)
```
In terms of the raw oriented numerator it is the test
`(F_1−E_PF_1)(F_2−E_PF_2)−Cov_P(F_1,F_2)`.
A mean-zero translation-covariant profile has zero one-point
score at the homogeneous base, so the last constant in this
raw test does not contribute there. That follows by translating
and averaging the profile, with the original spin seam restored
by determinant-one site signs. The two true scalar gauge-motion
contacts in (2) are not discarded; the strict-all-AP transported
heat and its additional contacts are separate problems.

## 2. The twice integrated Hodge cofactor in the same signed Z

Use fixed left Haar generators X_e,X_j along actual stored
links (indices include the Lie direction). Put
`K_j=X_j H`, `D_e(t)=X_e log w_t`,
`M_e(t)=X_e+D_e(t)`, and `Γ_j=X_j log G_v`.
Write `A=A_ej(U)` for one true Hodge geometry/color
coefficient (and any coefficient factored out of its local
Wilson row, with its actual derivative). Then (1) here
reads `Tr(C_v K_j)/2=X_j P−P Γ_j`. First integrate
Haar in e before expanding the derivative of the soft filter;
then in j only on the uncut polynomial part. The exact result is
```
 [∫ w_t A Tr((X_e C_v)K_j)/2]/Z(t)
   = E_t[ M_j(t) M_e(t) A + Γ_j M_e(t) A ]
     − [∫ w_t A Tr(C_v X_e K_j)/2]/Z(t).             (3)
```
Indeed X_e on the entire first cofactor trace also
differentiates K_j; its subtractive contact is written
explicitly. The sign of the double term is positive:
the two adjoints are −M_e and −M_j in the indicated
reversed order. The last contact X_eK_j is zero for two
distinct stored links of the original hopping stencil with
fixed basis (both directed hops of j depend solely on j).
For the same link, including two distinct left generators,
take the actual ordered second derivative. Moving a
field-dependent coefficient into A entails its actual product
derivatives. Differentiating (3) in t carries all source
contacts from M_e(t), M_j(t), the quotient and (when applicable)
the literal explicit test. No estimate on the remaining Γ
in the original signed state has been inferred.
This replaces only the cofactor derivative part of the
R178 force divergence, not its separately retained geometry,
profile, or quadratic Lie-residual pieces.

## 3. A two-ended geometry bound for the actual A of R178

Use `A=d_1* R_ρ L*`, `R_ρ=(Δ_U+ρ)^(-1)`, for fixed
0<ρ≤1, and the genuine covariant Wilson Laplacian on gauge
multipliers (not the spinor H). Fixed shifts of the link and
form indexing do not matter here. Let `k_ρ(x−y)` be the
scalar free resolvent kernel with the same lattice periods,
and `K_ρ=k_ρ(0)≤C+(Vρ)^(-1)` on comparable four-tori.
The unitary random walk gives the entrywise bound by k_ρ,
with `Σ_x k_ρ(x)=1/ρ` and sup k_ρ=K_ρ. All fixed local
stencil pieces in d_1*, L* and Δ_U have uniformly bounded
coefficients and their first and second left link derivatives.
Let `kt_ρ` be the sum of k_ρ shifted by a fixed finite
set of offsets large enough to accommodate these local
stencils. The actual entries at row link e and column root j
satisfy, with constants independent of both root locations,
```
 |A_ej|                         ≤ C kt_ρ(x_e−x_j),
 |X_e A_ej|+|X_j A_ej|          ≤ C(1+K_ρ) kt_ρ(x_e−x_j),
 |X_j X_e A_ej|                ≤ C(1+K_ρ)² kt_ρ(x_e−x_j).       (4)
```
Here when the column row K_j has one of finitely many adjacent
endpoints the corresponding location shifts are included in kt_ρ.
Each bound also holds in the fixed-dimensional color/form
coefficient norm.

To verify the new last line, differentiate the inverse twice:
```
 X_j X_e R =
   R (X_jΔ) R (X_eΔ) R + R (X_eΔ) R (X_jΔ)R
       − R(X_j X_e Δ)R.
```
The first two derivatives of Δ are rooted on the endpoints
of the respective actual stored links. In the product with
e insertion nearest the output root and j insertion nearest
the input, the two short kernels each cost K_ρ and the
middle kernel bridges the roots. In the reversed ordering
all three kernels bridge the two roots; majorize any two by
K_ρ and retain the other. The direct mixed Δ derivative
vanishes for distinct stored links, and for equal links its
two endpoints stay in the same finite stencil. A term with
derivatives on exterior d_1*/L* has the same bound: each
derivative fixes adjacency to the indicated output/input
stencil, or both link roots are within bounded distance.
One resolvent or product bridge is still present. A purely
local support condition is included in the shift envelope
(`k_ρ(0)≥1/(8+ρ)`). Thus each column sum over e of these
derivative magnitudes is bounded by
`C(1+K_ρ)²/ρ`, rather than ρ^(-2) or ρ^(-3)
from unconstrained operator norms. This is a genuine rooted
estimate for the covariance derivative geometry, not a
decay estimate for the signed tested coefficients.

## 4. Why the signed finite-width input cannot simply absorb this

Even at identity gauge links the actual exact Hodge multiplier
A has nonzero temporal read at arbitrarily separated slices.
For a fixed pair of distinct spatial ν,μ, use the entry from
the plane column to the ν link row. At flat links its symbol,
up to a nonzero fixed sign and factor, is
```
 (1−exp(−ip_μ)) Q_μ(p) (1+exp(ip_ν)) /
                   (ρ+Σ_l Q_l(p)),  Q_l(p)=2−2cos(p_l).
```
This follows from the exact order of L, its adjoint, and the
one-form codifferential in R178. Fix both indicated components
p_ν=p_μ=π/2, on a growing subsequence with period divisible
by four. In an unused direction (take the actual time axis)
the denominator is a nonconstant Laurent polynomial
`a−z−z^(-1)` with a>2 and nonzero reciprocal roots, while
the numerator is a nonzero constant. No uniformly fixed
Laurent read can equal it. On growing discrete tori a
fixed-degree competing symbol would give a polynomial with
more roots of unity than its degree after multiplication
by this denominator; the resulting Laurent identity is
impossible at a denominator root. Thus the external
#526/#528 *bounded-width* original current moments cannot be
applied to the exact operator in (3) merely because its
vacuum row is smooth. Finite-read R178 approximants require
explicit control in their growing degree and time width.

A separate barrier concerns the reciprocal b_v itself.
For these exact filters b_v(0)=0, b_v(v)=1/(2v),
and sup on the fixed spectral interval [−L,L] is ≤C/v.
If a real polynomial p approximates it uniformly to 1/(8v)
on that interval, then |p(v)−p(0)|≥1/(4v), hence some
|p'|≥1/(4v²) on [0,v]. Polynomial Bernstein's interior
inequality bounds that derivative by
`d ||p||∞/sqrt(L²−x²)`, so degree d≥c/v for v≤L/2.
This is a deterministic uniform spectral-approximation
limitation, not a veto on a weaker rooted or signed
expectation approximation. Equations (2)–(4) remove
B_u from the exact identities, but do not make the smooth
Γ term, the tested Lie-bracket residual, or the full
physical centered sum small.
