# Joint closure and the complete Ward insertion: an explicit marked bound

26 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Task: stage41-ward-20261124, Issue104; interfaces with Issue72 and Issue119.
Route: Wilson–Majorana. Scientific input main
aac65b7e7e20d09d761487254c62fb962c06301c.
This is a bounded conditional extension of the existing full-source
cluster theorem. It does not establish its physical input prices, the
interacting trajectory, or a construction milestone.

## 1. The existing theorem and the joint target

The merged W5 proof, [complete_grassmann_cluster_bounds.md][w5],
already handles the complete even Grassmann/source algebra, all original
Majorana coordinates, coincident source coefficients, repeated activities
and scalar normalization. Its symbols are retained below: R is the actual
reflexive conflict relation, w_i are complete activities with supports X_i,
b_i are their full norm prices, B is the October cover radius, a and delta
are the support exponents, gamma is the incoming rooted price, and q is
the branching bound. No new physical field or reduced source family is
introduced.

The companion [connected Majorana logarithm][fermion], equations(26)–(27),
already proves the same one-mark amplification for interaction variations
at fixed fermion covariance, and its many-mark extension. The present
calculation applies the original October gauge-activity tree estimate,
with its distinct complete-support supplier, and spells out its marked
tail. It does not claim the general marked-expansion mechanism as new.

The W5 hypothesis is

\[
 \sup_x\sum_{i:x\in X_i}
 b_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}
 \le\gamma,\qquad
 \frac{4(2B+1)^4\gamma}{\delta}\le q<1.
 \tag{1}
\]

For j+1 activity occurrences its full rooted connected contribution is
at most gamma q^j. The sum is bounded by gamma/(1-q).
The next physical task is to establish this representation and its prices
for the actual law

\[
 \nu_V(dU)=
 \frac{K^{\rm g}(U,V)\rho_k(U)f_k(U)}{\rho_{k-1}(V)}\,dU,
 \tag{2}
\]

while transporting the complete original Ward insertion in the same law.
The factor f_k, induced higher fermion interactions and all original
source contacts remain in (2).

The useful joint estimate is that the marked connected output is linear
in the complete incoming marked price. Its amplification factor is
exactly bounded by (1-q)^{-2}. Symmetry cancellations must already have
been combined in that marked input before its absolute norm is taken.
The estimate supplies no cancellation that has not been proved.

## 2. One complete mark, with the original repeated-label combinatorics

Use the scalar source parameter t already used to differentiate the W5
activity series. Each w_i(t) is a differentiable full even activity near
zero. A physical odd insertion is paired with its original odd source,
so it remains even in the joint algebra. Every spinor index is retained.
The conflict relation and complete supports are fixed throughout this
source differentiation. If a variation enlarges a support, that enlarged
support and its conflict relation must be supplied before applying (1).

For a countable activity family, differentiability is required in the
complete weighted Hit norm on a common neighbourhood, not merely for
each coefficient separately. In particular require

\[
 \lim_{t\to0}\sup_x\sum_{i:x\in X_i}
 e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}
 \left|
 \frac{w_i(t)-w_i(0)}{t}-\partial_t w_i(0)
 \right|_{h,\rho}=0,
 \tag{2a}
\]

and a common neighbourhood on which the ordinary complete Hit budgets
have a branching bound strictly below one. All gauge domains and radii
are common there. These are hypotheses of the actual derivative identity
in Section3. The ordered-jet version requires the corresponding stronger
norm and its original common-germ conditions.

Let d_i be complete norm prices for the marked activities
partial_t w_i(0), in the same sense as the marked/forced prices of W5
Section7. These are prices for the full inserted coefficients, with
their gauge dependence and contacts. The required incoming marked budget
is the explicit quantity

\[
 \sup_x\sum_{i:x\in X_i}
 d_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}<\infty.
 \tag{3}
\]

For a tuple z with j+1 occurrences, including repeated physical labels,
the exact derivative is

\[
 \left.\partial_t\prod_{v=0}^{j}w_{z(v)}(t)\right|_{t=0}
 =
 \sum_{u=0}^{j}
 \bigl(\partial_t w_{z(u)}(0)\bigr)
 \prod_{v\ne u}w_{z(v)}(0).
 \tag{4}
\]

The activities are even, so this order change introduces no extra sign.
All exterior signs inside each complete activity remain. The signed
connected graph coefficient is exactly W5 equation(18). For each fixed
tuple it multiplies (4), so the original signed graph cancellation is
performed before taking absolute values. Differentiation does not replace
that coefficient by a sum of absolute graph weights.

The root occurrence and the marked occurrence need not coincide.
In the W5 rooted-tree proof, choose the root as usual and retain all
j+1 choices for the marked occurrence. At each unmarked vertex use (1);
at the marked vertex use (3). The vertexwise support payment, child
factorials, common cover bound and occurrence factorial are unchanged.
Thus its full rooted bound for exactly j+1 occurrences is

\[
 (j+1)q^j
 \sup_x\sum_{i:x\in X_i}
 d_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}.
 \tag{5}
\]

One can equally follow the positive tree proof with an auxiliary
nonnegative formal variable: replace every vertex price b_i by
b_i+t d_i, and retain its coefficient linear in t at every step.
The Hit bound is linear in these prices. Every subsequent multiplication
and summation has nonnegative coefficients. Consequently the argument
is coefficientwise; it is not differentiation of an arbitrary numerical
inequality.

For gamma=0 all unmarked activities have norm zero. Only the single
marked occurrence survives, and (5) has the same limiting interpretation.

Summing (5) from j=m gives the explicit complete marked tail

\[
 \boxed{
 \frac{q^m\bigl((m+1)-mq\bigr)}{(1-q)^2}
 \sup_x\sum_{i:x\in X_i}
 d_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}.}
 \tag{6}
\]

Indeed

\[
 \sum_{j=m}^{\infty}(j+1)q^j
 =\frac{d}{dq}\frac{q^{m+1}}{1-q}
 =\frac{q^m\bigl((m+1)-mq\bigr)}{(1-q)^2}.
 \tag{7}
\]

At m=0 the factor is (1-q)^{-2}. At q=0 a tail with m>0 is zero.
Normal convergence on a common source neighbourhood, or the finite
algebra coefficient identity followed by the majorant (6), justifies
the marked connected series. The existing common-germ and gauge
derivative hypotheses remain necessary at Healthy boundaries.

For the W5 ordered gauge-jet norm, the same marked bound has the
already-derived multiplicative anchor payment

\[
 (2B+1)^{4\,\mathrm{power}\,\mathrm{order}}
 \frac{(\mathrm{power}\,\mathrm{order})!}
 {\epsilon^{\mathrm{power}\,\mathrm{order}}},
 \tag{8}
\]

and requires that additional epsilon support reserve in both (1) and (3).
Here epsilon is the existing W5 anchor reserve. It is not available
again for a different support conversion.

## 3. The logarithm and its normalization

W5 proves Gas(R,w)=exp Log(R,w) on the stated domain. Therefore the
source derivative computed by (4) is exactly

\[
 \partial_t\operatorname{Log}(R,w(t))
 =
 \operatorname{Gas}(R,w(t))^{-1}
 \partial_t\operatorname{Gas}(R,w(t)).
 \tag{9}
\]

This identity concerns the full source algebra. It does not divide by
a physical background Pfaffian, remove saturation, or discard any
generated fermion degree. Nonvanishing comes from the actual connected
representation and its hypotheses, not a volume-independent assertion
that an extensive scalar factor is close to one.

If the physical normalization depends on t, its derivative must be
retained. In the source notation of W5 equation(42),

\[
 \partial_t\Phi_{k-1}
 =
 \partial_t\!\left(\tfrac12\chi^T C D_{\mu,z}(V)\chi\right)
 -\partial_t\operatorname{Log}(R,w(V,\chi,\eta,J))
 +\partial_t\operatorname{Log}(R,w(V,0,0,0)),
 \tag{10}
\]

with the derivative of any original reference source factor included.
The last term is evaluated only after differentiating the actual
normalization prescription. A field-mixing supersymmetry variation
cannot in general be interchanged with setting the retained fields to
zero. Equation(6) alone therefore does not certify a complete
supersymmetry Ward defect: the reference, Jacobian, measure, kernel and
normalizer terms must first be assembled in the physical marked supplier.

## 4. Why ordinary closure and symmetry control help each other

The action and the complete Ward insertion use the same branching
constant and the same conditional measure. From (1) and (6), the exact
sufficient numerical pair at q<=1/2 is

\[
 \text{ordinary connected output}\le2\gamma,\qquad
 \text{marked connected output}\le
 4\sup_x\sum_{i:x\in X_i}
 d_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}.
 \tag{11}
\]

Thus smallness of the complete insertion is propagated linearly when
the ordinary closure price is controlled. Conversely a proven Ward
relation constrains the marked activity and the permitted mass/current
counterterms before absolute estimation, preventing one from charging
symmetry-cancelling contributions independently. This is a potential
improvement to the physical supplier, not an automatic bound on the
supersymmetry-invariant interactions.

The pair (11) is not a contraction theorem. A hypothetical separately
proved scale factor 1/3 for the matched full residual would give, at
q=1/2,

\[
 \frac{1}{3(1-1/2)^2}=\frac43>1.
 \tag{12}
\]

If that SAME physical scale factor were independently proved and all
other conversion costs were paid, q<=1/4 would instead give

\[
 \frac{1}{3(1-1/4)^2}=\frac{16}{27}<1,\qquad
 \sum_{j=0}^{\infty}\left(\frac{16}{27}\right)^j
 =\frac{27}{11}.
 \tag{13}
\]

These are exact sufficient arithmetic checks. The factor 1/3 is not
proved here or inferred merely from engineering dimension. The actual
Ward insertion retains additive mass, current mixing, all contact
terms and the thermal seam; all must be matched and bounded in the
unchanged theory. No physical operator is removed to obtain (13).

## 5. The immediate coupled supplier

The actual remaining theorem should establish, on one common admitted
mass/coupling domain, all of the following for the same generated output:

1. The exact full activity representation of (2), including the
   interacting body factor, complete source dictionary, gauge jets,
   scalar normalization and correlated rough-field events.
2. The complete marked representation of the original Ward insertion,
   including the actual blocking-kernel variation and all contact and
   reference responses. Algebraic boson/fermion cancellations enter
   before the prices in (3).
3. Enough support/radius and mass/coupling margin to apply the next
   step to both outputs, together with the physical scaling bound on
   the matched residual.

The source and symmetry parts of this theorem are one induction problem.
An isolated fixed-period Ward zero does not supply these prices.
The linear marked estimate proved here strengthens the interface of
the existing W5 theorem; it does not settle any of these physical
admission hypotheses.

## 6. Verification and attribution

The analytic bound follows from the imported rooted-tree proof and the
explicit mark-position count above. The companion finite verifier checks
the marked gas/log identity by two different expansions, retaining the
original connected graph signs, repeated labels, twelve Majorana test
generators and four additional source generators. It also checks failure
when the source-only contact or repeated-label terms are omitted.
Those exact finite identities do not certify physical conditional-gauge
prices or scale uniformity.

The W5 algebra theorem, its original October source and original authors
retain their attribution. This note's new contribution is the explicit
complete one-mark constant and tail, the normalization qualification,
and their joint-induction use. The conditional contraction arithmetic
was pointed out by the separately tasked locality_review agent.
Separate review is recorded beside this note.

[w5]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md
[fermion]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md
