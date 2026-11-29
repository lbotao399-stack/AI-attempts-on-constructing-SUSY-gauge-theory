# Structured Haar contractions on the original BV/Ward trajectory

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`; original theta-zero Wilson–Majorana B08.3.
Input: [PR 228](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/228),
`0325a3c896573496f97788d120467392999c42d0`.
Input tree: `7316761eaf74b0723634029ecf7c207e1050cf95`.
Independent branch: `work/149-bv-structured-haar-20261129`.
Explicit stack base: `work/149-bv-exact-center-20261129`.

**The complete separated-source Haar algebra now gives an exact reduced
two-history error Gram. Its off-diagonal vanishes by a signed cancellation,
and its numerator squared norm is at most half the previous one. Structured
character integration supplies a trajectory-valid scalar tail and a stopping
test at the actual current. The required physical signed centers and
determinant margin remain open. Reviewed score stays `1011/25 = 40.44`;
40.45 is not established.**

## 1. An exact contraction of the original thirteen bilinears

Keep

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad\widehat c_2=Z_Nc_2>0,
\]

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1.
\]

The [complete-source calculation](orientation/pointwise_reality_and_history_pairing.md)
first proves that all six original unweighted Berezin polynomials are real
at every original gauge field. The full `gamma_1 gamma_3` Berezin change
restores the action and both spinor readouts without changing any gauge
link, thermal arc or source. This includes singular retained charts.

Brackets with subscript `Haar` below are the original auxiliary bilinears:
two complete fermion copies share one auxiliary gauge history. They are
not expectations in the interacting Wilson measure. Average independent
link center signs before taking absolute values. Four clover leaves can
survive only by pairing as identical geometric plaquettes. The original
probe and sink supports are disjoint; a magnetic sink at `t-1` or `t+1`
cannot pair with an electric sink or a magnetic sink at `t`. Consequently

\[
\boxed{
\langle(\widehat s_i+\widehat\tau_i)\widehat\tau_j\rangle_{\rm Haar}=0,
\qquad
\langle(\widehat s_i+\widehat\tau_i)\widehat c_j\rangle_{\rm Haar}=0,
\quad i,j\in\{1,2\}.}
\tag{1}
\]

All adjoint Pfaffian and source coefficients are retained in (1). The
equalities hold at every admissible mass for the whole original period
family. They are not physical weighted orthogonality claims.

The original product weight and its common finite approximation are
symmetric under exchanging their two independent histories. Average a
kernel with its exchanged value before bounding it. Denote the resulting
auxiliary Gram by the inherited notation with superscript `paired`.
The original thirteen bilinears suffice to compute it exactly:

\[
\begin{aligned}
\mathcal K^{\rm Haar,paired}_{11}
={}&\frac12\mathcal K^{\rm Haar}_{11}
 +\langle\widehat\tau_1\widehat\tau_2\rangle_{\rm Haar}^{2}
 -\langle\widehat\tau_1^2\rangle_{\rm Haar}
  \langle\widehat\tau_2^2\rangle_{\rm Haar},\\
\mathcal K^{\rm Haar,paired}_{22}
={}&\frac12\left[
\mathcal K^{\rm Haar}_{22}
 +\langle\widehat s_2\widehat c_1\rangle_{\rm Haar}^{2}
 +\langle\widehat s_1\widehat c_2\rangle_{\rm Haar}^{2}
 -2\langle\widehat s_1\widehat c_1\rangle_{\rm Haar}
    \langle\widehat s_2\widehat c_2\rangle_{\rm Haar}
\right],\\
\mathcal K^{\rm Haar,paired}_{12}={}&\boxed{0.}
\end{aligned}
\tag{2}
\]

The last equality comes from adding two oppositely signed contractions.
The original unpaired off-diagonal need not vanish. Its value is not
discarded or inferred from diagonal positivity. The exact decomposition
into history averages and half differences proves

\[
0\preceq\mathcal K^{\rm Haar,paired}\preceq\mathcal K^{\rm Haar},
\qquad
\mathcal K^{\rm Haar,paired}_{11}
\le\tfrac12\mathcal K^{\rm Haar}_{11}.
\tag{3}
\]

Both histories and the full electric-magnetic pairing remain. The actual
diagonal values relative to `(Z_N c_2)^4` are still unevaluated.

## 2. A character tail measured against the same actual current

The [character theorem](character/structured_character_tail.md) expands
each original plaquette kernel in normalized SU(2) characters. Here
`tr_(n/2)` is the trace in the representation of dimension `n+1`, and
`I_(n+1)` is defined by its positive convergent Bessel series in that proof:

\[
e^{-\beta_N(1-\operatorname{tr}_2U_p/2)}
=\sum_{n=0}^{\infty}
\frac{2(n+1)^2N^{-4}I_{n+1}(\beta_N)}{\beta_N}
\frac{\operatorname{tr}_{n/2}(U_p)}{n+1}.
\tag{4}
\]

The coefficients multiplying the normalized characters are positive
and sum to one. The character contractions themselves remain signed.
Combine the full incident source, Pfaffian and character factors at
each link before its exact Haar integration. Local parity and invariant
tensor constraints annihilate incompatible terms before a bound is
taken. Arbitrarily large compatible labels can still circulate on
closed plaquette surfaces, so the physical series does not terminate.

Use the character proof's `q_(N,J)` for the omitted positive coefficient
mass on one plaquette. Its exact definition and rigorous bound give

\[
J=\lceil64\log N\rceil-2,
\quad q_{N,J}<N^{-128},
\quad 1-(1-q_{N,J})^{12N^4}<N^{-123}.
\tag{5}
\]

At `N=36`, `J=228`. This is a representation cutoff with a complete
remainder, not a universal gauge cubature or a physical field restriction.

The shared error bound from the character proof can use the sharper
matrix (2), because the exact and finite two-history weights are symmetric:

\[
\begin{pmatrix}
(P-P^{\rm char,J})/(Z_Nc_2)^2\\
(\widehat\delta-\widehat\delta^{\rm char,J})/(Z_Nc_2)^2
\end{pmatrix}
\begin{pmatrix}
(P-P^{\rm char,J})/(Z_Nc_2)^2&
(\widehat\delta-\widehat\delta^{\rm char,J})/(Z_Nc_2)^2
\end{pmatrix}
\preceq
\frac{[1-(1-q_{N,J})^{12N^4}]^2}{(Z_Nc_2)^4}
\mathcal K^{\rm Haar,paired}.
\tag{6}
\]

The **same thirteen bilinears** also supply the current error:

\[
|\widehat c_2-\widehat c_2^{\rm char,J}|
\le[1-(1-q_{N,J})^{6N^4}]
\sqrt{\langle\widehat c_2(U)^2\rangle_{\rm Haar}}.
\tag{7}
\]

When the calculated current center exceeds this radius, their difference
is a certified lower bound for the actual `Z_N c_2`. Substitution only
on the right of (6) then certifies the normalized error without the old
universal current lower bound. Neither this stopping test nor the small
scalar tail (5) has yet been completed on the original lattice.

The finite character weight has an explicit two-term force boundary.
The proof differentiates it exactly and retains every original source,
Pfaffian, cubic and normalization contact. It does not use the finite
Ward identity as a center estimate.

## 3. What was actually integrated

The [local tensor calculation](tensor/structured_haar_bilinears.md) uses
the complete twelve-coordinate Wilson fine block, with one Haar link and
two fixed noncommuting spatial links. It computes all 2048 even-source
coefficients and all 2048 first mass coefficients. The four- and six-source
contact families are included. The open two-source Haar tensor has all
66 source positions and is a `66 by 66` matrix of rank nineteen.

The exact polynomial sphere relation is applied after combining signed
factors. For original degree-thirteen readouts, 1015 direct moment slots
suffice for a bilinear; reducing the combined product first leaves at
most 560 nonzero moment slots. These are local counts, not bounds on the
growing global tensor network.

The executed fixture uses a common `35 by 35` moment tensor with 197
nonzero entries for its full 66-source tensor. Its separate six full
four-spinor clover-form boundary readouts use 84 shared monomials.
Their assigned boundary holonomies are auxiliary data, not the original
separated thermal sites. One explicit signed cancellation is

\[
\frac{2995163663}{420}-\frac{3031921411}{420}
=-\frac{9189437}{105}.
\tag{8}
\]

This is the auxiliary `fixture_s2,fixture_s1` Haar pairing. The complete
signed tensor is saved, including every off-diagonal entry. Its reuse
counts are:

| Executed local family | Products with shared contractions | Products evaluating pairs separately |
| --- | ---: | ---: |
| Full 66-source tensor | 53558 | 228064 |
| Thirteen auxiliary scalar bilinears | 7082 | 12807 |
| Twenty-one auxiliary scalar bilinears | 7746 | 20690 |

These count scalar products in a specified exact contraction, excluding
polynomial formation and bit complexity. Both direct Ward and BV can
reuse the same complete source table. No speedup over direct Ward is
established.

The character calculation independently integrates the same complete
fixture against `exp[-4 log36 (1-tr_2 U/2)]`. All thirteen weighted
bilinears are evaluated from 91 signed rational character coefficients,
with seven shared Bessel values. A positive lower bound for the same
auxiliary current is certified using its Haar diagonal, rather than a
universal normalization. Its numerator-to-determinant ratio lies strictly
between three and four. This validates signed orientation and the current
error test; it does not give a small residual even for this auxiliary
problem, and gives no physical endpoint evidence.

## 4. Exact staple integration on the original period family

The [staple calculation](staple/exact_independent_link_integration.md)
integrates all temporal links with `x_1+x_2+x_3=0 mod 3` in one batch.
No two share a plaquette. There are exactly `N^4/3` such links, including
odd multiples of three. Each conditional one-link source polynomial is
integrated by derivatives of the entire scalar function

\[
\int dH(U)e^{v\cdot q}
=\sum_{k=0}^{\infty}\frac{|v|^{2k}}{4^k k!(k+1)!}
=\frac{2I_1(|v|)}{|v|},
\qquad |v|\le24\log N.
\tag{9}
\]

Here `v` is the actual six-staple coefficient vector defined in that
proof. The series defines the value at a zero staple, so no singular
chart or source term is lost. At `N=36` this integrates 559872 original
links exactly. The remaining staples are coupled entire functions;
they do not retain a finite polynomial degree in the remaining links.
This exact batch has no gauge-action tail, but does not evaluate the
remaining physical center. The scalar Bessel interval check in that
proof is not promoted to a full current-normalized error.

## 5. Verification, acceptance and remaining calculation

The primary checks contain seventeen exact method groups: five local
tensor/source groups, four character groups, four real-source/history
groups, and four staple groups. Separate analytic reviews independently
check the source coefficients, local Haar contractions, character and
force identities, original separated support, and the entire staple
formula. Each review binds the inspected proof and code bytes. These are
internal AI analytic reviews, not human refereeing or formal verification.

The [acceptance record](acceptance/acceptance_review.md) distinguishes
the all-period algebraic theorems from executed auxiliary calculations.
The [packet verifier](verify_packet.py) checks frozen provenance and
replays only the declared finite checks. Passing these checks does not
establish any additional endpoint or limiting estimate.

Still needed is an actual original same-mass integrated sign bracket
whose possible numerator zeros have a nonzero determinant, or an
alternative admissible sequence proving

\[
\boxed{
\beta_N=4\log N,\qquad |m_N|\le1/2592,\qquad
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.}
\tag{10}
\]

The first missing estimate is the signed contraction of the remaining
physical gauge network together with the diagonal size in (6), at the
same original masses. No original `N=36` center or asymptotic tuned
family is obtained here. Newly accepted completion credit is zero.
The ledger, rubric, direct Ward branch and all earlier packets are
unchanged.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
