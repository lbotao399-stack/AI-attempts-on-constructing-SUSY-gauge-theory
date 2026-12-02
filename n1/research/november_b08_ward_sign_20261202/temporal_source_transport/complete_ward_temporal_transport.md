# Inward temporal transport of the complete original Ward defect

2 December 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra
Pro, `/root/temporal_intertwiner`. Task `cliff40-16`, Issue 150.

The complete original Ward defect, including its force, product,
Bianchi, Wilson and point-split cubic terms, has an exact adjunction
that makes its full inward temporal transport contractive. This is a
consequence of the published physical four-step Ward identity, with
its exact mass domain checked below. The published identity is not
claimed as new. The new consequence retains any existing bound in the
normalization of the original propagated current. An initially small
bound in that normalization is still needed for the Ward sign.

## 1. The exact full source that is being transported

The original action-variation defect is `B=B_0+m chi`, where `B_0`
denotes precisely the complete mass-independent field polynomial in
[ward], equation (1):

\[
\begin{aligned}
B_0(x)={}&-R(x)+\sum_a\gamma(F^a)(W\lambda)^a(x)\\
&+\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}D_W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\end{aligned}
\tag{1}
\]

The symbols on the right are the original Ward definitions. In
particular `R` contains all three product, Bianchi and force defects;
the differentiated Wilson matrix retains its two endpoint hoppings,
their full spinor matrices and the antiperiodic seam. No term of the
point-split cubic source is removed.

Use the existing four-step notation `T^(4)_Phi` of [ward], whose
boundaries are two slices before and after the source center. The
complete ordered source polynomial is inserted before integration of
the interior gauge and Majorana variables. The source map is linear
and keeps all coincident terms; it is not replaced by a product of
elementary mapped fields. Source equations (13)–(16) give

\[
\begin{aligned}
\left(T_{B_{0,a}}^{(4)}\right)^\dagger
&=\sum_b(-C\gamma_0)_{ab}T_{B_{0,b}}^{(4)},\\
T_{B_0}^{(4)}
&=-T_{\partial_0^cS_0}^{(4)}-mTT_\chi^{(2)}T,\\
T_{\partial_0^cS_0}^{(4)}
&=\frac12\left(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2\right).
\end{aligned}
\tag{2}
\]

All four output spinors remain. The same adjunction holds for
`T^(4)_(B_0+m chi)` and `T^(4)_(partial_0^c S_0)`. The two-step `S_0`
has the opposite adjunction sign; reversal of its temporal difference
supplies the second sign in (2).

Equation (2) is an identity on the complete physical Hilbert space.
Its proof performs the original divergence-free Haar/Berezin variation
inside the unfixed strip between arbitrary physical boundary
wavefunctions, before temporal gauge fixing. The center-supported
variation changes no boundary field. Its cubic density derivative,
all source contacts inside the strip and both incident link derivatives
are part of that proof. The gauge transformation used subsequently to
identify the positive transfer acts trivially on those physical
boundaries.

This is not a raw equality of unintegrated field polynomials. Inserting
it into a coincident additional source still requires the original
Ward contacts. Two disjoint complete four-step strips, as used below,
meet the published hypotheses.

## 2. Exact applicability at the negative endpoint

The printed source theorem states a small mass cap. Its reflection and
strip arguments use only the following mass facts:

\[
m\in\mathbb R,\qquad
\kappa=\frac1{2(m+4)},\qquad
0<\kappa<\frac16
\quad\Longleftrightarrow\quad m>-1.
\tag{3}
\]

To check that no hidden cap is needed, use the original canonical
spatial matrix and density:

\[
\begin{aligned}
B_m&=(1+m)I+W_s,&0\le W_s\le6I,\\
(1+m)I&\le B_m\le(m+7)I,\\
F_m^{\rm can}
&=e^{-c^TA_{\rm can}c/2}
\det B_m\,\Gamma(B_m^{-1})
e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\end{aligned}
\tag{4}
\]

For every fixed `m>-1`, the full density in (4) is positive and has a
continuous positive lower eigenvalue on the compact spatial gauge
space. The pairing factors are invertible and all their finite
derivatives are bounded at a fixed regulator. Consequently its full
coherent map, normalizations and bounded strip kernels used in (2)
are well defined on this entire connected interval. No background
many-time Pfaffian inverse enters that construction.

The reflection of the Wilson mass term uses only that its coefficient
is real. The cubic coefficient contains `X D_W`; differentiating a
link kills the mass term exactly. The zero-divergence variation and
strip integration by parts also contain no estimate involving the
cap. Thus the proof of (2), with exactly the same source normalizations,
works directly for every `m>-1` and `beta>0`. In particular it applies
to `m=-1/2`, `beta=4 log N`, for every admitted `N`. This is a
verification of the published identity's structural hypotheses, not
an extension of its unrelated quantitative cap estimates.

## 3. Full temporal transport keeps the original current denominator

For `t=N/3`, all complete sources in (2) have nonnegative two-arc squared norms
with powers `t-4` and `N-t-4`. Their complete adjunction makes the joint
spectral weights symmetric under interchanging the transfer energies.
For `0<=k<=N/6`, each pair therefore decreases when the two powers are
changed to `t-4+2k` and `N-t-4-2k`: the absolute difference of those
powers does not increase.

For the original complete `B_0`, this gives the explicit bound with
the **same original full-current denominator on both sides**:

\[
\boxed{
\frac{\displaystyle\sum_a\left\|
T^{(t-4+2k)/2}T_{B_{0,a}}^{(4)}
T^{(N-t-4-2k)/2}\right\|_2^2}
{N^3 Z_N c_2(t)}
\le
\frac{\displaystyle\sum_a\left\|
T^{(t-4)/2}T_{B_{0,a}}^{(4)}
T^{(N-t-4)/2}\right\|_2^2}
{N^3 Z_N c_2(t)},\qquad0\le k\le N/6.}
\tag{5}
\]

The denominator is strictly positive by the original current-domain
theorem [domain] and retains its actual interacting long-distance decay. It is
not changed to the norm of a shifted source. Equation (5) also holds
with the complete action-variation defect `B_0+m chi` in both
numerators, because the two summands have the same adjunction.

No inverse-transfer bound is asserted: all powers in (5) are
nonnegative. If one writes the corresponding formal source motion as
`T^k T^(4)_(B_0) T^(-k)`, its only use here is this closed two-arc
product. The rightmost negative power has already cancelled against
the original arc.

Every differentiated and cubic piece is transported **inside the
complete sum**, including all its mixed terms. A derivative or cubic
piece separated from that sum need not have this same bound. Nothing
in (5) extends the contractive interval to an outward shift.

## 4. What still must be compared to the original full current

At the specified mass the physical strip identity is

\[
T_{B_0}^{(4)}-\frac12TT_\chi^{(2)}T
=-T_{\partial_0^cS_0}^{(4)},
\qquad
S_0=\gamma_0(\chi^B-\chi^E).
\tag{6}
\]

The companion calculation [padding] proves the inward derivative
bound by the full centered second difference. Its proof applies also
to `S_0`, whose opposite unitary adjunction still gives symmetric
squared spectral weights. For `1<k<=N/12`, (6) therefore yields

\[
\begin{aligned}
&\sum_a\left\|
T^{(t+2k-4)/2}
\left(T_{B_{0,a}}^{(4)}-\frac12TT_{\chi_a}^{(2)}T\right)
T^{(N-t-2k-4)/2}\right\|_2^2\\
&\qquad\le
\frac{2}{k^2-1}\left(\frac{k-1}{k+1}\right)^k
\sum_a\left\|
T^{(t-2)/2}T_{(\chi^B-\chi^E)_a}^{(2)}
T^{(N-t-2)/2}\right\|_2^2.
\end{aligned}
\tag{7}
\]

The exact coefficient is at most `1/32` when `k=floor(N/12)`, for
every `3|N`, `N>=36`. In (7), however, the right-hand source is
`chi^B-chi^E`, whereas the original denominator in (5) is the norm
of `chi^B+chi^E`. The existing complete source-plane theorem provides
no uniform conditioning comparison between these two directions.
The fixed original Ward separation must also be respected; (7)
controls an inward column and cannot be moved back outward at no
cost.

Thus complete temporal source transport **preserves** an
original-current-relative bound for the entire original Ward defect,
including the point-split cubic and differentiated density terms.
It does not manufacture the initially small bound. The remaining
quantitative problem is the complete current-plane comparison and
the original ordered placement at the prescribed Ward readout. The
interacting inequality `P_N(-1/2,4 log N)<0` remains unproved here;
the score remains unchanged.

The adjacent `verify_complete_temporal_source_padding.py` also checks
the complete strip-defined `B_0` and `B_0+m chi` combinations at the
four exact masses `-15/16,-1/2,0,2`. It verifies their unitary
adjunction, the unchanged original-current denominator under inward
transport, both thermal arcs and the exact source-plane comparison
(7). The combined derivative and full Ward replay passes 471 exact
assertions. The full point-split field-polynomial and physical strip
integration by parts remain the cited primary theorem, not an inference
from these finite auxiliary matrices.

## Immutable inputs

[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_defect/strictness/full_ward_defect_adjoint.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[domain]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/compact_mass_domain_and_current_positivity.md
[padding]: complete_temporal_source_padding.md

The full Ward source [ward] has Git blob
`fe4608211f6a5f446ec334451e326bb1cb7d63e3`; the source-plane input [plane]
has blob `2a8f3caa952f006a14ecb0e413dc485b4f856846`.
The positive-current domain source [domain] has blob
`593f72a6af25a2f269276baf11e03be727cd3e24`.
The complete graded source map used by both is pinned in [padding].
