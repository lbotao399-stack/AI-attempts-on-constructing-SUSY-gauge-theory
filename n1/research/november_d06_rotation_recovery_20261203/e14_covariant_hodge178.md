# R178: actual Wilson plane forces reduce to the full force and quadratic curvature

D06 Issue #300 / evidence PR #303, operator Renko6626; native
ChatGPT Astra. Parent `8031da81c4bf9947468958d08c22df756acc2e78`,
main at input `ed62429208e2c7aa478ad453887eff4bdad61bb3`,
frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`.
One original adjoint Wilson–Majorana field, spatial P / temporal AP.
Inputs [R176](e14_soft_clover176.md),
[R177](midpoint_and_plane_force177.md), and original E14 eq. (4),
Wilson specialization §9, blob `c0622959cf28b586e86b71bf18abdea4ca146998`.
This is an exact original finite-volume decomposition of the
literal fourth-leaf endpoint term, not a bound on the signed H4
angular statistic or on the separate strict all-AP held heat.

**Result.** Although the plane forces cannot be replaced by the
full force at one link, their **differentiated endpoint
combination** has a test-dependent covariant resolvent
decomposition into the true total Wilson gradient, a locally
quadratic curvature defect, and a controlled resolvent mass
remainder. In the original signed normalization the first term
is exactly a Haar divergence of the *whole* tested cofactor.
The spatial read and the derivative contribution from the
resolvent geometry can both be bounded. No typical or globally
weak gauge assumption is used for these identities.

## 1. Actual plaquette two-form; exact force and cube defect

Work with periodic adjoint gauge site multipliers, not antiperiodic
spinors. Let T_j shift forward one site and parallel transport
the Lie value via Ad U_j; T_j is unitary on the site norm
`〈X,Y〉=-2 Tr XY`. Write D_j=T_j−I, Q_j=D_j*D_j,
and define exterior difference `d=sum_j e_j\wedge D_j`
on anchored antisymmetric forms, with d_k its degree k part.
No assertion that d²=0 is used. Write
```
 B_(νμ)(x) = (Q_(νμ)(x)−Q_(νμ)(x)^(-1))/8
```
on pairs ν≠μ, with Q_(νμ)(x) the actual ordered fundamental
(+ν,+μ,−ν,−μ) plaquette. Here Q_j without a pair subscript
means the positive difference operator above. The two-form
is antisymmetric, because the reversed face at the same
root is exactly the inverse. The actual R177 two-face
partial Wilson force on the positive ν link is
```
 F^g_(ν;μ) = (I−T_μ*) B_(νμ).
```
Indeed T_μ* moves the forward leaf to the inverse of the lower
face based on the same positive ν link. The factor 1/8 is the
R177 left-link derivative in the literal action. Thus on every
field the complete force F^g=∇_Haar E_g satisfies
```
 F^g = d_1* B.
```

For three distinct axes i<j<k, let P_xyz be the actual length
three transport along those axes in the displayed order, to the
opposite cube vertex, and let C_j act on fundamental multipliers
by covariant shift. Swapping the first two axes gives an unshifted
face based at the cube root; swapping the last two gives a face
transported along the first axis. Therefore the two exact
products of adjacent path ratios both equal P_ijk P_kji^(-1):
```
 Q_ij (C_j Q_ik) Q_jk = (C_i Q_jk) Q_ik (C_k Q_ij).
```
The path orders on the first side are ijk→jik→jki→kji and on
the second ijk→ikj→kij→kji. Expand each unitary factor as I plus
its chord defect: the difference of linear sums equals a sum of
products of at least two nearby chord defects. Taking the
anti-Hermitian part is linear, with Alg(Q)=Q−Q*; multiplying by
1/8 gives exactly the components of (up to the chosen side sign)
`E=d_2 B`. Consequently E is pointwise bounded by a fixed
sum of products of two actual plaquette chords from its cube,
not by a global gauge potential. This derivation allows arbitrary
noncommuting gauge links including rough ones; higher products
are bounded by quadratic ones since every chord is bounded by 2.

## 2. Covariant Laplacian and the true geometric remainder

Put Δ=Σ_j D_j*D_j componentwise, and let ε_j and ι_j be
exterior creation and its adjoint. Their anticommutation yields
the exact form identity, on degree 2,
```
 d_1 d_1* + d_2* d_2 = Δ + C_U,
 C_U = Σ_ij ε_j ι_i [D_j,D_i*].
```
Here scalar site operators commute with exterior indices, and
same-axis commutators vanish since the T_j are unitary. Each
distinct-axis commutator is the difference of two genuine
two-hop transports along the same endpoints. Its coefficient
norm is at most a constant times the chord of their actual
connecting oriented plaquette (taking the adjoint action
only changes the constant). Thus C_U B is another local
quadratic curvature term. Put
```
 W_2 = d_2* E − C_U B
 Δ B = d_1 F^g + W_2.
```
Every entry of W_2 is bounded by a fixed finite stencil sum of
products of two neighboring original fundamental chords.
With `κ_p=||U_p−I||`, `κ=max_p κ_p`, and counting site
and plaquette sums, bounded incidence gives
```
 ||W_2||_2 ≤ C (Σ_p κ_p^4)^(1/2),   ||B||_2≤C (Σ_p κ_p^2)^(1/2).
```
Indeed product bounds can be replaced by a sum of local squared
chords, then squaring and summing costs only bounded repetitions.
Neither aggregate has been shown small in the physical signed law.

## 3. Exact finite-scale reduction of the endpoint term

Use any fixed deterministic `0<ρ≤1` and R=(Δ+ρ)^(-1).
It is smooth on all gauge fields. R177's positive-μ two-leaf
clover after applying ad is exactly `2 ad((I+T_ν*) B_(νμ))`,
so the complete fourth-leaf second-difference factor is
```
 L_(νμ) B = −2 Q_μ (I+T_ν*) B_(νμ),
```
before the actual profile and its factor 1/4. The fixed ad
identification can equivalently be kept outside L. Multiplication
by the real test, placement in the Wilson hopping rows, and
all fermionic coefficients belong to the dual test for L.
The other endpoint piece proportional to T_μ ε−ε is **not**
folded into this formula, nor are the two mass/source contacts.

From the true Δ equation the desired complete direction roster
has the literal decomposition
```
 L B = L R d_1 F^g + L R W_2 + ρ L R B.                 (1)
```
In contrast to single-link force replacement, this changes the
dual test across links. Here is a useful price on both residual
terms (the finite roster can be included in ||·||). Put
`X=D_i, Y=D_j`; expanding (Y X^*X) first gives
```
 Re〈Q_i h,Q_j h〉
 = ||XYh||² + Re〈[Y,X]h,XYh〉 + Re〈[Y,X*]Xh,Yh〉.
```
In the first error use Young and in the second the
actual O(κ) connecting-plaquette commutator bound.
With ∥D h∥²=Σ∥D_i h∥² this proves
```
 Σ_i ||Q_i h||² ≤ C( ||Δh||² + κ||Dh||² + κ²||h||²).
```
On h=R f the three terms cost 1, Cκ/ρ and Cκ²/ρ²
in squared operator norm. Also [Q_μ,T_ν*] is O(κ);
commuting I+T_ν* in the L row therefore gives
```
 ||L R||_(2→2) ≤ C(1+κ/ρ),
 ||L R W_2 + ρLRB||_2
 ≤ C(1+κ/ρ)[ (Σ_p κ_p^4)^(1/2) + ρ (Σ_p κ_p²)^(1/2) ].      (2)
```
For example, pointwise on a uniformly weak field with κ≤κ_0
and chosen `ρ=κ_0≤1`, its size is O(κ_0² sqrt(V)),
quadratic rather than linear. Do **not** choose a nonsmooth
field-dependent maximum for ρ in a Haar derivative; the
true-law study can choose a deterministic scale and retains the
explicit factor in (2) on its whole support.

For a literally finite-read version replace R by the Chebyshev
polynomial R_M for `(x+ρ)^(-1)` on `[0,16]`, degree M,
with `||R_M−R||≤C ρ^-1 exp(-c M sqrt(ρ))`.
Indeed for y=1−2x/16 the reciprocal has the Poisson series
`(ρ(ρ+16))^(-1/2)(1+2Σ_(j≥1) r^j T_j(y))`
with `r=exp(-2 asinh(sqrt(ρ/16)))`.
The tail gives the displayed norm. The original Δ has nearest
neighbor read, so the stencil of R_M has radius M and L,d
add only a bounded number of original links. Applying
`L R_M` in (1) without dropping any term adds an explicit
error `L (R−R_M)(Δ+ρ)B` with norm
`≤C ρ^-1 exp(-c M sqrt(ρ)) ||B||`.
No finite read is asserted for a separate fermionic cofactor.

## 4. Original signed Haar divergence and its rooted geometry price

Let `Xi` be the actual dual coefficient of the selected endpoint
in the R172/R176 orientation differential, including test profile,
both genuine scalar factors, spin/hop placement and the polynomial
oriented Pfaffian adjugate times the smooth rational f_v score.
It is smooth for v>0 including Pfaffian zeros. By linearity,
the original term is `Z^(-1) ∫ e^(−β E_g) 〈Xi,LB〉 dU`. Keep this denominator and all
cofactors intact. The force term of (1) equals exactly
```
 Z^(-1) ∫ e^(-β E_g) 〈F^g, d_1* R L* Xi〉 dU
   = (β Z)^(-1) ∫ e^(-β E_g) div_Haar(d_1* R L* Xi) dU.
```
This is integration by parts for the original bosonic Haar weight
on the whole compact space. No division by an individual signed
conditional integral, and no selection of a single term as the
entire Ward identity. The divergence acts on both the resolvent
geometry and the actual signed/source coefficient.

For comparable tori the geometry part has a useful *rooted*
bound. Write `A(U)=d_1* R L*`, and let k_ρ be the scalar
periodic resolvent kernel of Δ at all identity links. The positive
walk expansion of R compares its block norms pointwise by k_ρ,
since all adjoint hops are isometries. Here `Σ_z k_ρ(z)=1/ρ` and
`sup_z k_ρ(z)≤k_ρ(0)≤C+(Vρ)^(-1)` by the four-dimensional
free Fourier sum with the exact zero mode kept. A and its
local stencils are bounded entrywise by a constant times a
fixed finite sum of shifts of k_ρ, denoted `ktilde_ρ`.
A derivative on a link e of the two external finite stencils is
nonzero only in a bounded adjacency neighborhood of that stencil.
For the middle derivative `∂_e R=−R (∂_e Δ) R`, the two blocks
of ∂_e Δ are rooted at the ends of e. The output row of A indexed
by e starts within bounded distance of precisely those endpoints.
One scalar resolvent factor in this sum is thus bounded by
k_ρ(0); the other sums to 1/ρ over e at fixed input j. In particular
for the three fixed basis generators on each link, componentwise,
```
 Σ_e |∂_e A_(e,j)| ≤ C ρ^-1 (1+(Vρ)^(-1)),
 |div_Haar(A Xi)| ≤ C ρ^-1(1+(Vρ)^(-1)) Σ_j |Xi_j|
       + C Σ_(e,j) ktilde_ρ(x_e−x_j) |∂_e Xi_j|.        (3)
```
The same bound includes finite exterior-form and color indices.
The derivative of each outer stencil satisfies the first
bound with k_ρ summed only once: for the left stencil it is
local to the output and is followed by that scalar kernel;
for the right one its derivative instead fixes e near j.
This is a geometry estimate, not smallness of these physical
source-weighted sums or of the original signed normalization.
Incidence constants depend only on the four-dimensional stencil.

To use (1)–(3) for D06 one still needs signed source-sensitive
estimates of the differentiated coefficient and of the quadratic
residual (or a cancellation before these absolute values).
A logarithmically weak typical curvature alone would not yet
yield the necessary power of a. The strict all-AP R160
closed-word marked heat and both genuine contacts remain
separate. No status, grade, G entry, or proof of a tuned cutoff.
