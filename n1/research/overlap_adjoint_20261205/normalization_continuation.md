# Complete-row normalization and a decreasing source comparison

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`.
Human operator: Li Botao. Integration: ChatGPT GPT-6 Astra Pro, `/root`.
Scientific input for the three main suppliers:
`5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`.
The magnetic comparison additionally uses merged PR #351 at
`76eb934178340dd5dea4af99c30529472f3a2ed8`.
Integration preserves PR #349 at main
`0dc1e61d49774492b7f992d01f386402136871b4`.

## 1. Exact complete-row normalization

The [adaptive theorem](adaptive_full_circle_normalization.md) uses every
original and additional row. The positive metric already in its exact
Schur identity satisfies

\[
1\le1+FF^*\le\frac{15}{7}1,
\]

\[
\operatorname{Re}\big[(1+FF^*)^{1/2}S(1+FF^*)^{1/2}\big]
=\big[(1+FF^*)^{1/2}S(1+FF^*)^{1/2}\big]^*
 \big[(1+FF^*)^{1/2}S(1+FF^*)^{1/2}\big].
\]

The invertible change of all retained Grassmann coordinates therefore
restores the original overlap circle. Its exact Berezin factor is
`det(1+FF*)^(-1/2)`. Both chiral kernels, all terminal coefficients,
the signed auxiliary Pfaffian, and the original contacts survive.
The original physical coisometry has centered parameter and scalar contact

\[
x=\frac{b+1}{B+1},\qquad \frac{B+1}{2B}.
\]

The determinant correction is computed for every nested partition in the
proof, and its complete off-diagonal block bound is

\[
\frac{960}{7}b^2\exp[-2^{-22}d/b^2].
\]

This gives a concrete interface for further estimates. The full normalized
matrix is not identified with the overlap of a new Wilson stencil; its
adaptive geometry and every generated interaction still need actual
next-input estimates. The exact inverse-source identity also shows why
this coordinate change alone cannot improve an unbounded physical inverse
moment. [Distinct internal AI review](adaptive_full_circle_normalization_review.md).

## 2. Strictly smaller comparison with the same source constant

The [fixed-floor hierarchy](fixed_floor_compensation_hierarchy.md) keeps
the physical zero-mode floor `x=3/(8N^2)` while increasing compensation
order. In the notation defined in that proof,

\[
\max\{u,x\}\le g_{k+1}(u)\le g_k(u)\le u+x(1-u)\le1.
\]

The middle inequality is strict at `0<u<1`. All fine coordinates remain
in `G_k=det[g_k(D^*D)]^(1/4)`, and the original complete source estimate is

\[
|I_J(U)|\le\left(1+64\sqrt{\frac83}\right)^{r/2}G_\infty(U),
\]

with exactly the same constant as order three and the same Gram factor
for arbitrary original source rows. The limiting scalar is explicit:

\[
g_\infty(u)=u\exp\left[
\int_{e^{-\gamma_{\mathrm E}}u/[x(1-u)]}^{\infty}\frac{e^{-t}}t\,dt
\right],\qquad g_\infty(0)=x,\quad g_\infty(1)=1.
\]

In particular, every exact zero mode still contributes its original
comparison floor. For every admitted field and `N>=96`,

\[
0\le\frac14\sum_{\sigma_i(D)\ge3\sqrt{\log N}/N}
\log\frac{g_\infty(\sigma_i(D)^2)}{\sigma_i(D)^2}
\le\frac{3}{8N^4\log N}.
\]

At each fixed cutoff, taking the order limit inside the unchanged gauge
integral proves

\[
Z_0\le\int G_\infty\,d\mu_\beta
=\lim_{k\to\infty}\int G_k\,d\mu_\beta
\le\int G_3\,d\mu_\beta.
\]

No interchange with the fine-cutoff limit is made.
[Distinct internal AI review](fixed_floor_compensation_review.md).

## 3. What magnetic fields rule out

The [magnetic calculation](fixed_floor_magnetic_obstruction.md) applies
the limiting scalar to the actual admitted family of PR #351. At the exact
normalized action value `beta E/N^4=9/2`,

\[
\frac{T_b}{p_0}\le\left(\frac{449}{2}\right)^{r/2},\qquad
\log\frac{G_\infty}{p_0}
\ge\frac{2e^{-26}}{117\sqrt2\,\pi}\frac{N^2}{\sqrt\beta}.
\]

Both estimates persist with the stated explicit constants on positive-Haar
neighborhoods. Thus a normalized action-shell bound alone cannot give a
cutoff-independent pointwise bound for this homogeneous comparison.
The actual fixed-rank terminal source remains bounded on those fields.

The specified controlled static saturation has, nevertheless, an integrated
contribution at most `exp(-4N^4 log N)` in the original vacuum units at
sufficiently fine cutoffs. The theorem states the exact preceding Haar
bound and its domain. It gives no estimate on the complement and does not
disprove the unrestricted integral criterion.
[Distinct internal AI review](fixed_floor_magnetic_review.md).

## 4. Critical mass response with a fixed gauge calibration

For a fixed gauge-only calibration and the original regular Ward quotient,
the [mass-response theorem](mass_even_gauge_calibration.md) proves

\[
\partial_m\beta_0(\beta,0)=0,\qquad
\left.\partial_m\mathfrak m\right|_{\beta_0,m=0}
=\left.\partial_m\mathfrak m\right|_{\beta,m=0}.
\]

Along the local branch holding the gauge reading fixed, its first nonlinear
coupling correction is exactly

\[
\left.\frac{d^3}{dm^3}\mathfrak m(\beta(m),m)\right|_{m=0}
=\partial_m^3\mathfrak m
-3\frac{\partial_m^2\beta_0}{\partial_\beta\beta_0}
\partial_\beta\partial_m\mathfrak m.
\]

The complete original mass insertion and every differentiated source contact
are retained, including four-zero-mode saturation. Its complex-mass bound
uses the actual original partitions:

\[
|Z_m-Z_0|\le|m|^2(Z_1-Z_0),\qquad |m|\le1.
\]

The required mass slope and analytic radius are not proved uniform on the
running physical family.
[Distinct internal AI review](mass_even_gauge_calibration_review.md).

## 5. Acceptance and reproducibility

These four bounded results alone complete no new atomic gate. In particular,
C14 still requires the original gauge-integrated physical source estimate,
and C15 still requires every actual output to meet its next-input hypotheses.
B08.5 still requires the complete physical mass/domain identification.
The [unchanged acceptance map](score_40_8_acceptance_map.md) records the
input scores `184/5=36.8` and `1012/25=40.48`; its least attainable target
meeting both user bounds is `204/5=40.8`. Cross-route coverage is a different
quantity and supplies no overlap credit.

The [separate gate audit](normalization_gate_audit.md) also checks B10
against the actual Wilson structural precedent. Its dependency-order
exception does not supply overlap's missing positive endpoint. The complete
source identity preserves the current negative reflected witness, so B10
remains incomplete as well.

The exact checkers and the root replays are recorded in
[the verification receipt](normalization_continuation_receipt.json).
They compare complete finite source polynomials and exact algebraic
identities. They do not compute a full physical gauge integral. Proofs,
separately tasked internal AI reviews, finite tests and unresolved uniform
estimates are identified separately. No external human review or formal
machine certification is claimed.

Signed: ChatGPT GPT-6 Astra Pro, `/root`.
