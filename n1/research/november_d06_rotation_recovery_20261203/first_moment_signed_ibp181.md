# R181: the actual signed H³ bracket moment has an explicit contact-subtracted fourth-order coefficient

D06 Issue #300 / evidence PR #303; human operator Renko6626,
native ChatGPT Astra. Parent
`73eeae02fb883e7bc3d1a98854b5335dbcbc1b81`, input main
`f05edd12652ce05f09b14cd6e60ed7b399e4714e`, frozen D06
`496b64b7c802cf87e13431a8b22630ea45a352a2`.
Keep the original spatial P / temporal AP Wilson–Majorana
functional and its true signed Z. Use [R179's W_br](hodge_lie_residual179.md),
[R180's first actual H³ moment](tested_lie_bracket180.md), and
the genuine signed fixed-roster limits of external [PR #528][patch]
and [two intervals][two]. This is about the first four-hop
Wilson moment and fixed time/read support, not the full rational
cofactor or angular limit.

**Result.** On a single actual root link, the fixed-read bracket
velocity has Haar divergence starting at *two* plaquette differences.
Its first Wilson moment can be put into the total-force signed Haar
identity, gaining a quantitative order even though #528 itself
does not give a rate for a zero cubic moment. After retaining the
two explicit source contacts, the actual connected two-reader
quantity is O(β^-4) for unscaled fixed qpoly sources, and its
β⁴ coefficient is a finite Gaussian quadratic cumulant. In
particular O(β^-4) applies to the unmodified quantity when the
source readers do not touch the active link. The parents'
full H4 budget remains open.

## 1. Literal local velocity and divergence: the missing linear coefficient is zero

Fix a positive stored link e, with starting site x, and a genuine
fixed-degree polynomial replacement R_M for the gauge-form resolvent
of R178. Keep the actual L and fixed E14 profile weight in its root
row. The bracket velocity V_e given by this row of L R_M W_br
(with actual endpoint factor 1/4 included) can be expanded as a
finite linear combination of terms
```
       [ Ad(U_γ) B_p , Ad(U_δ) B_q ],    B_p=(Q_p−Q_p*)/8.
```
Here each transport has a bounded path to the root at x.
Each p,q is an original oriented plaquette. This follows directly
from the two brackets of R179 and the finite shift stencil of
L R_M and d_2*: parallel transport preserves the bracket.
All degrees and counts, times of each local patch and transport,
and coefficient magnitudes stay fixed as β,N vary. No exact
infinite-read R_ρ is equated with this representative.

Write `Y_e=Σ_a V_e^a X_(e,a)` with the original orthonormal
T_a=−iσ_a/2, V_e^a=〈T_a,V_e〉 using −2Tr, and left derivatives
X_(e,a). Then `div_Haar Y_e=Σ_a X_(e,a) V_e^a`. We prove its
literal polynomial contains at least two true face differences,
in the following exact contractible-word sense.

- A derivative on a transport leaves the two original chord
  factors in its bracket, with only finite unitary factors and
  the actual Lie-generator insertion changed.
- A derivative on a face Q_p omitting e is zero. If it uses e
  then for sufficiently large periods it uses that edge once.
  For that actual occurrence `X_(e,a)Q_p=±C_a Q_p`, with
  C_a the adjoint of T_a transported from the start of e to
  the face base along the appropriate prefix. For a negative
  traversal use the prefix through the negative edge and the
  minus sign. Hence
```
 X_(e,a) B_p = ±[C_a Q_p + Q_p* C_a]/8
             = ± C_a/4 + terms with one chord of p .
```
  After the outside transport to the start of e the first
  term is ±Ad(U_ℓ)T_a/4 with ℓ a bounded **closed** nearest
  neighbor path at that start. Its winding is zero for N
  larger than its length. Sort the steps in the lifted
  lattice, swapping adjacent unequal axes and canceling
  opposite steps. Each unequal-axis swap contributes one
  actual elementary face conjugated by the preceding
  transport. A finite telescoping of these changes
  expresses Ad(U_ℓ)−I with at least one actual face
  difference. No commutativity assumption is used.
  The remaining flat term vanishes for each a:
  `〈T_a,[T_a,B]〉=〈T_a,[B,T_a]〉=0`.
  Thus the face derivative term, with its other undifferentiated
  bracket face, also contains at least two chords.

The resulting scalar is gauge invariant: under each local
gauge rotation, X_(e,a) and the V_e coefficients change by the
same real constant orthogonal coordinate change at x.
Equivalently the actual Haar divergence of an equivariant
one-link field is invariant. The expansion can be used termwise
with the Lie index contracted over a; each term is a local
gauge-invariant polynomial with finitely many oriented chord
factors. If a term has more than two chords, keep them exactly,
not a perturbative Taylor equality.

In original Wilson weak units let `D_{e,β}=β div_Haar Y_e`.
Replacing each chord by β^-1/2 times its scaled face variable
expresses it in a fixed polynomial roster with uniformly
bounded coefficients. Its local free rule at leading order
is a real homogeneous quadratic `D_e^G(X)` in the Gaussian
curl X of #528; higher powers carry explicit vanishing β
factors. This is also an unambiguous prescription for D_e^G:
use the exact sorted-face expansion above, take its terms
with exactly two scaled face factors, then set the unscaled
transport links to identity as in #528. Since all rewrites
are genuine levelwise identities, their explicitly obtained
lowest weak Taylor coefficient on curl fields is independent
of the chosen sorting path.

## 2. The original H³ coefficient and full two-source contacts

Let `O_e=Tr[H³ Y_e H]` with the full genuine two-sided
Wilson link variation in Y_e H. By the actual length-four
identity of R180, at periods >4,
`Tr H⁴ = const−4Σ_p Tr_Ad Q_p`.
With the genuine `E_p=1−Tr_f Q_p/2`,
`Tr_Ad Q_p=(Tr_f Q_p)^2−1`,
and original action gradient, this gives
```
 O_e = − Σ_p Y_e Tr_Ad Q_p
     = 8 Y_e E_g + T_e,
 T_e = 4 Σ_(p touches e) (Tr_f Q_p−2) Y_e E_p .
```
There is no four-hop winding/AP sign; the derivative of the
full original H in O_e includes both directions and their signs.
Tr_f Q_p−2 is exactly quadratic in chord norm; Y_e E_p
has two velocity chords and one force chord. Thus T_e
is a local gauge-invariant polynomial of at least five chord
factors (it may have additional transports), not a signed-space
supremum of a remainder.

Let F_i, i=1,2, be actual real fixed finite closed-adjoint-word
scalar readers with no winding, including the fixed-degree
localized qpoly mass derivative representation, each with
fixed coefficients or fixed bounded mass-dependent coefficients.
Their supports can be placed in any allowed configurations
below. Use *true* signed means and covariances, for gauge-only
readers. Put
```
 μ_i=<F_i>_P, C_12=Cov_P(F_1,F_2),
 S=(F_1−μ_1)(F_2−μ_2)−C_12.
```
Let `J_e(λ,U)=−λ^T C (Y_e D_W) λ/2` be the full
original Grassmann bilinear obtained by differentiating the
actual negative exponent, divided by no pointwise Pfaffian.
This is a gauge-invariant local word after contracting its
color index with V_e; it has the original AP carried by the
hopping row. In the full gauge–Berezin integral,
differentiating the actual signed P equals integrating
J_e times that exponent, also at zeros. Haar integration
of the divergence of the entire tested row with w=e^(-βE_g)
and *this signed P* yields exactly
```
 κ_P(O_e,F_1,F_2) − (8/β) C_e
   = (8/β) <(div_Haar Y_e + J_e) S>_P + <T_e S>_P,     (1)
 C_e = Cov_P(Y_e F_1,F_2)+Cov_P(F_1,Y_e F_2).
```
Here E_P includes the original normalized gauge–Berezin
insertion when a λ argument occurs. The signs follow from
`0=∫w[(div Y_e−β Y_e E_g)P S+(Y_eP) S+P Y_e S]`.
Both contacts are shown before any estimate. For readers
that do not contain the active link, both centered
derivatives vanish exactly, even if supports meet the
other geometric factors. When readers do meet e this is
a contact-subtracted statement; do not delete C_e.

## 3. The actual fourth-order coefficient at fixed support

Use #528's actual domain N≥36, β→∞ and
4≤β≤B0 log N with real m in a fixed compact subset of (−1,∞),
and N sufficiently large for the fixed word paths above.
Use a fixed number of gauge-invariant words of bounded
lattice diameter, supported in one or two bounded-width
time intervals, including the root bracket patch and both
readers. Spatial placements and the separation of the
two intervals may otherwise vary as in #528. Repeated
positions are allowed, with contacts as in (1).
Uniformity in all such placements/m and bounded fixed
coefficients is all that is used.

As in [the fixed read proof](signed_finite_read_bracket181.md),
write `S_i=β(F_i−F_i^flat)`. The exact orthogonal
trace-square and ordered finite face expansion express each
as a fixed polynomial in scaled faces and unscaled links.
Its free leading value is a real homogeneous quadratic
`S_i^G(X)`. Thus `β² S` has bounded signed fixed-roster
moments and converges in the applicable tested-word sense
to `(S_1^G−E_G S_1^G)(S_2^G−E_G S_2^G)−Cov_G(S_1^G,S_2^G)`.
It is legitimate to replace the two true means and
covariance here by their Gaussian values with o(1)
after scaling: the means, product mean and companion
fixed-roster expectations converge uniformly by #528.
No positivity of P and no absolute normalization
comparison is used to bound these components.
Since `β^(5/2) T_e` is likewise an allowed fixed
polynomial roster, `<T_e S>_P=O(β^(-9/2))`.

In β J_e, the leading two scaled face factors in
β V_e multiply a **single** actual flat link bilinear.
For each color a its free Wick contraction is zero:
the flat Wilson fermion two-point function is color
identity, while (Y_e D_W) in that row carries the
traceless `ad(T_a)` (with its original spin factors
and continuation signs). The free gauge factors, including
the two qpoly readers, are independent of that Wick
contraction. All other terms vanish under the same
fixed-roster limit. Thus `β³ <J_e S>_P=o(1)`.
For the divergence use the degree-two local D_e^G
from §1, giving
```
 β⁴ [ κ_P(O_e,F_1,F_2) − (8/β) C_e ]
       = 8 κ_G(D_e^G,S_1^G,S_2^G) + o(1).             (2)
```
Both sides are in the original E14 row and scaled
complex/real trace conventions of H³; the Gaussian
cumulant is evaluated on the same periodic finite
lattice, not on a separately assumed continuum.

For real symmetric quadratic forms in X write
(D_e^G=X^T A X, S_1^G=X^T B X, S_2^G=X^T C X),
using a common finite list of the face/color coordinates.
If `K` is their actual free covariance from #528,
the right-hand coefficient in (2) is
```
      64 Tr(K A K B K C).
```
Indeed whitening on the support of K reduces the cubic
coefficient of the Gaussian logarithmic moment generating
function to `(1/2)(2^3/3)` times the trace of the cube
of the whitened coefficient sum. Taking its mixed
derivative gives 8 times the displayed trace by cyclicity
and transpose symmetry for the symmetric factors.
Singular Gaussian covariance causes no difficulty.
The trace is bounded for the stated fixed roster,
including arbitrary separation; hence (2) gives
O(β^-4) for the contact-subtracted statistic. We do
not claim the coefficient is nonzero, nor an additional
rate on the little-o. The actual contact expectation C_e
can have a larger unscaled algebraic order before
averaging. In each actual occurrence of e in a scalar
closed word, Y_e F_i inserts ±ad(V_e) with its literal
rebasing. Its color trace at identity of the remaining
closed word is zero; subtract that identity and use the
same contractible telescope to produce at least three
chords. The free limit of β^(3/2)Y_e F_i is therefore cubic
and odd, while the centered β-scale of the other scalar
is even. In the same original #528 signed scope,
C_e=o(β^-5/2), so its displayed 8/β factor is
o(β^-7/2). No uniform O(β^-4) bound for the two unremoved
contacts follows. This is the genuine contact of (1),
not a replacement for the separate R160 heat contacts.

This is an actual finite-read first-moment source
estimate in the original signed state. It neither
replaces the untruncated rational b_v/C_v, charges the
growing cutoff/degree of the scalar project, nor allows
summing the error with a physical normalization
`a^(-2)K^8`. The existing R160 contacts and all-AP
held heat are a separate equation. D06 stays partial.

[patch]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f05edd12652ce05f09b14cd6e60ed7b399e4714e/n1/research/joint65_20261211/wilson_patch_limit_dec12.md
[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f05edd12652ce05f09b14cd6e60ed7b399e4714e/n1/research/joint65_20261211/wilson_two_interval_limit_dec12.md
