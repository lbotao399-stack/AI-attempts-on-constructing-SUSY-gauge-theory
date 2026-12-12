# R180: two-root spatial control of the smooth reciprocal in the original Wilson stencil

D06 Issue #300 / PR #303, original AP/P Wilson–Majorana.
Human operator Renko6626, native ChatGPT Astra. Parent
`9cfd37664c204c7290a9b4a4d459a78aa5ca2f60`, main
`27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c`.
Uses the actual [R179 root](rooted_oriented_cofactor179.md) and
[signed source split](signed_connected_hodge180.md), with all
their normalization restrictions. No new bound on the signed
gauge *average* is asserted.

Write H for the actual Wilson Hermitian matrix, comparable
four-torus periods, `m_*=sup_x |m_x|`, and
`b0=m_*+N_min^-2`. For a bounded site patch A let E_A
be its coordinate inclusion; use fixed-cardinality patches
A, B at any positions and their graph distance d(A,B).
The R179 real part bound and free-root diagonal yield
`Tr E_A* Π_s E_A ≤ C_A(s+b0)`, for the actual signed H
projector Π_s on |H|≤s. Denote
`L_v=1+log(1/v)+b0/v` for 0<v≤1 (the fixed H norm
is absorbed into constants). For any complex spectral
point z with |z|≤C_0 v and |Im z|≥c_0 v and integer q≥1,
```
 ||E_A* (H−z)^(-q) E_B||
     ≤ C_q v^(1−q) L_v exp(−c v d(A,B)).
```
This improves the naive v^(-q) prefactor in the mass window
`b0<<1`; if b0≫v the explicit b0/v remains. 
It does not assert v-independent spatial decay.

## 1. Keep the true two roots in the conjugated resolvent

Let R=(H−z)^−1. Split the real spectrum into |λ|≤C v
and dyadic outer shells, with C large enough relative to C_0.
On a shell of size s≥Cv, |λ−z|≥s/2; in the lowest
shell use |Im z|. Taking the local spectral trace for one
root yields
```
 ||R E_A||_HS² + ||E_A*R||_HS² ≤ C (v+b0)/v² .
```
For the undifferentiated two-root block, split into the
same shells and apply Cauchy–Schwarz to the two spectral
root traces. The bound at s≥Cv is C(s+b0)/s: its
constant part sums to O(log(1/v)) over shells up to the
uniform Wilson norm, and the b0 part to O(b0/v). The
lowest shell costs C(1+b0/v). Thus
`||E_A*R E_B||≤C L_v` before any distance estimate.

Now multiply each site by `exp(φ(x))` with
`φ(x)=−γ v min(d(x,A),d(A,B))`, a true bounded
Lipschitz function on the torus (not a gauge change).
Then `D=e^φ H e^(−φ)−H` has norm ≤Cγv by the original
nearest-neighbor rows; on-site terms are unchanged, and
the seam entries have the same norms as before. For γ
small depending only on c_0 and the stencil,
`||R D||,||D R||≤1/2`. The conjugated inverse R_φ
therefore has each of the two one-ended rooted HS norms
at most twice the original bound. For its two-root
block use `R_φ=R−R D R_φ`; the correction is bounded
by the product of those two end factors times Cγv,
which is `O(1+b0/v)`, not O(1/v).
For a power q≥2 keep the left and right rooted factors
of R_φ and use `||R_φ||≤C/v` for each middle factor,
giving C_q v^(1−q)(1+b0/v). Undoing the site weights
contributes `exp(−γ v d(A,B))`. No inverse at real spectral
zeros, no complex gauge link and no probabilistic law
appears in this calculation.

## 2. The smooth reciprocal inherits two spatial bridges

For the exact R172 or fixed-order R176 score f_v, the
smooth odd reciprocal `b_v(x)=(1−f_v(x))/x` is proper
rational and `b_v(x)=v^-1 b_1(x/v)`. It has no pole at
zero, and its poles v ζ are at the same fixed nonreal
rational positions as for the score; repeated poles
are allowed. A partial-fraction coefficient of
`(H−v ζ)^(-q)` is C_(ζ,q) v^(q−1).
For any actual bounded finite-support local Wilson rows
J on A and K on B, the derivative uses exactly
```
 D[(H−z)^(-q)][J] =
        −Σ_(i=1)^q (H−z)^(-i) J (H−z)^(-(q+1−i)).
```
Each term in its trace against K has **two** bridges,
each between A and B; the power `v^(1−q)` of their
product cancels the residue factor `v^(q−1)`.
Finite support dimensions and row norms give
```
 |Tr K b_v(H)|/2 ≤ C_K L_v,
 |Tr K D b_v(H)[J]|/2 ≤ C_(J,K) L_v² exp(−c v d(A,B)).
```
For the first bound just use the same-patch rooted result;
for the derivative finite trace Cauchy–Schwarz or the two
finite operator norms suffice. A field-dependent J,K is
frozen inside the displayed directional derivative; when
differentiating actual coefficients, their respective
derivative/contact terms have to be carried separately.
The conclusion counts neither volume nor all link pairs;
it applies to literal original site or link rows, with
bounds on their finite matrices. It also applies to a
difference of b at comparable scales by the same constants
(up to the scale comparability bound).

The directionally differentiated b part was moved off
the reciprocal in (3) of the other note for the exact
Hodge divergence; this estimate can instead be used when
off-diagonal source locality is needed. The general
interacting regulator at the physical mass need not have
b0≲v, nor is v d(A,B) large for arbitrary physical
separations on the deep band. An absolute integrated
bound on these gauge functions against P still costs
the true `Z_abs/Z` (or the larger B_u) unless
a signed source estimate is supplied. In particular
the exact connected identity does not license treating
the original spacetime Pfaffian as a probability law.
