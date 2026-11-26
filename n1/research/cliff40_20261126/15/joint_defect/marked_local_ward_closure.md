# A local Ward estimate from the complete connected-activity budget

26 November 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `joint_ward_flow` research agent.
Proposed bounded home: Issue #149, `cliff40-15`, Wilson–Majorana / C15.
Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.

## 1. Scope and the additional result

The pinned [complete finite-cutoff Ward identity][ward] retains every
source contact, the point-split cubic term, and coefficientwise exact
transport through the normalized block. This note adds a **rooted local
estimate for one complete Ward insertion and a mixed Ward/gauge
insertion**, using the very same connected-activity prices as the action.
The constants and the occurrence tail are explicit. An earlier unpublished
local draft of the transport calculation was consulted for duplication
control; none of its claims is needed as a premise here.

This is an analytic consequence of a supplied activity representation and
its marked prices. It does not prove that the actual interacting conditional
Wilson law supplies those prices. No milestone or score change follows.
All statements use the complete field and source algebra, with the full
normalized gauge law. None uses a positive physical conditional Majorana
expectation. There is no Lean implementation in this packet.

The key source is [complete_grassmann_cluster_bounds.md][cluster], equations
(2)–(7), (17)–(26), (29), and (41)–(42). Its full coefficient norm, ordered
gauge derivatives, supports, conflict relation, and cover number remain
unchanged. We use `Q_xi` from [current_and_ward.md][ward], equation (15),
and its complete defect, including the mass, Wilson, point-split cubic,
source-contact and thermal-seam terms. This note concerns one odd Ward
variation; it does not prove closure of the four-supercharge algebra.

## 2. The scalar body must stay in the same calculation

Write the actual W1/W5 density in its existing notation as

\[
\rho_{k-1}(V)E_{k-1}(V,\chi,\eta,J)
=\rho_{k-1}(V)
e^{-\chi^TCD_{\mu,z}(V)\chi/2}
\frac{\operatorname{Gas}(R,w(V,\chi,\eta,J))}
     {\operatorname{Gas}(R,w(V,0,0,0))}.
\tag{1}
\]

Equation (1) is the exact physical supplier required by the cited source,
not an identity established here for an arbitrary incoming interaction.
Where its scalar body is nonzero, its full negative logarithm is

\[
-\log\rho_{k-1}
+\tfrac12\chi^TCD_{\mu,z}\chi
-\operatorname{Log}(R,w(V,\chi,\eta,J))
+\operatorname{Log}(R,w(V,0,0,0)).
\tag{2}
\]

Apply `Q_xi` to **all four terms in (2)**. The last term is a scalar
function of the gauge field before the variation, but its variation is
generally linear in the gluino. Evaluating a function at zero Majorana
field and applying the odd variation do not commute. In particular,

\[
Q_\xi\operatorname{Log}(R,w(V,0,0,0))
\ne
\left[Q_\xi\operatorname{Log}(R,w(V,\chi,\eta,J))\right]
 _{\chi=\eta=J=0}
\tag{3}
\]

in general. The right side is not an allowed replacement for the left.
If an exact supplier puts the same scalar gas in `rho_{k-1}`, its Ward
variation cancels before taking a norm. That cancellation must be proved
from the complete density identity, rather than imposed as a convention.

An exact algebraic control makes the issue explicit. Let `u` be one
commuting gauge-test coordinate and retain twelve Grassmann generators
`chi_1,...,chi_12`. Use the odd derivation

\[
Q_\xi u=\chi_1,\qquad Q_\xi\chi_2=2u,\qquad
Q_\xi\chi_1=Q_\xi\chi_3=\cdots=Q_\xi\chi_{12}=0.
\tag{4}
\]

This is an auxiliary finite algebra control, not a replacement Wilson
regulator or a proposed supersymmetry transformation. The complete gas is

\[
\operatorname{Gas}
=1+u^2+\sum_{r=1}^{6}\chi_{2r-1}\chi_{2r},
\qquad Q_\xi\operatorname{Gas}=2u\chi_1-2u\chi_1=0.
\tag{5}
\]

Its body-normalized logarithm retains every saturation coefficient:

\[
\log\frac{\operatorname{Gas}}{1+u^2}
=\sum_{n=1}^{6}\frac{(-1)^{n+1}}{n(1+u^2)^n}
 \left(\sum_{r=1}^{6}\chi_{2r-1}\chi_{2r}\right)^n.
\tag{6}
\]

The exact variations are

\[
Q_\xi\log\frac{\operatorname{Gas}}{1+u^2}
=-\frac{2u}{1+u^2}\chi_1,
\qquad
Q_\xi\log(1+u^2)=\frac{2u}{1+u^2}\chi_1,
\qquad Q_\xi\log\operatorname{Gas}=0.
\tag{7}
\]

Thus a treatment of the normalized fermion part alone would create an
apparent breaking even when the full density is exactly invariant.
The finite verifier retains all twelve generators and checks cancellation
of every coefficient in (6), including degree twelve.

## 3. The exact one-mark connected identity

Use the original activities `w_i`, their nonempty supports `X_i`, and
their original reflexive conflict relation `R`. Enlarge an activity's
declared support when necessary to contain **both** its complete original
dependence and the complete dependence of its Ward variation. The
representation and its prices must use those same supports from the
start; an unsupported shrinkage is not permitted.
The index set, conflict relation, and declared supports are fixed on the
common smooth chart where (10) is differentiated. No derivative of a
moving eligibility boundary is silently folded into a smooth activity.

Suppose the complete activity norm has the original Hit budget

\[
\sup_x\sum_{i:x\in X_i}
 b_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}\le\gamma,
\qquad
\frac{4(2B+1)^4\gamma}{\delta}\le q<1,
\qquad |w_i|\le b_i.
\tag{8}
\]

The norms in (8) are the entire source norm (2) of the cited source, or
its complete ordered-jet norm (4). Here `a>=0`, `delta>0`, `gamma>0` and `B` retain
their source meanings. For the full Ward variation use nonnegative
majorants `b_{i,xi}` and its Hit budget `gamma_xi`:

\[
|Q_\xi w_i|\le b_{i,\xi},\qquad
\sup_x\sum_{i:x\in X_i}
 b_{i,\xi}e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}
\le\gamma_\xi.
\tag{9}
\]

These are bounds on the **already combined** exact activity variation,
not on an unsigned list of individual boson and fermion contributions.
If the density uses a varying kernel or conditional law, its full derivative
and normalizing denominator must have been included in this marked family
by an exact identity. Equation (9) is not supplied merely by (8).
These are derivatives of the regular complete amplitudes. If a varied
gauge field changes a hard eligibility flag, the exact weak density
variation must include its interface contribution or a proved cancellation
in the assembled density. The unmasked derivative theorem cannot simply
differentiate that flag as zero.

For `n=j+1` occurrences in the original signed connected series, all
`w_i` are even. The graded Leibniz rule therefore gives the exact identity

\[
Q_\xi\operatorname{Log}(R,w)
=\sum_{n=1}^{\infty}\frac1{n!}\sum_z
 \operatorname{coefficient}(R,z)
 \sum_{v=1}^{n}(Q_\xi w_{z(v)})\prod_{u\ne v}w_{z(u)}.
\tag{10}
\]

The odd marked factor is written on the left. It crosses only even
activities, so there is no omitted sign. Repeated labels at different
occurrences remain distinct. The conflict graph coefficient is summed
with its original alternating signs before the norm is taken.

The rooted sum of terms of occurrence order `n` in (10) obeys

\[
\sum_{\substack{\text{all }n\text{-occurrence terms}\
                  x\in\cup_vX_{z(v)}}}
 e^{a\operatorname{coverNumber}(B,\cup_vX_{z(v)})}
 |\text{complete marked term}|
\le n\gamma_\xi q^{n-1}.
\tag{11}
\]

Here the left side includes the coefficient `1/n!`. Consequently, for
every integer `m>=0`,

\[
\boxed{
\sum_{n=m+1}^{\infty}\text{the rooted marked price at order }n
\le
\gamma_\xi q^m
 \frac{(m+1)-mq}{(1-q)^2}.}
\tag{12}
\]

At `m=0` the full marked logarithm price is `gamma_xi/(1-q)^2`.
Unlike a bound using a global inverse norm, (12) has no lattice-volume
factor. Its uniformity is exactly the uniformity of (8)–(9).

### Proof of the coefficient in (11)

Use a commuting nonnegative **bookkeeping** variable `t` only in the
majorants, replacing every `b_i` by `b_i+t b_{i,xi}`. It is not a new
physical source or a change of normalization. The Hit inequality becomes
coefficientwise `gamma+t gamma_xi`. The original tree proof, equations
(22)–(26) of the cited source, is built from products, sums and positive
scalar payments. Before any normalization by the Hit constant, each
rooted tree of `n` vertices has `n` Hit payments and `n-1` support payments.
The child-factorial cancellation and parent-map count are unchanged.
Thus the same proof holds coefficientwise in the nonnegative polynomial
majorants and gives

\[
\frac{4^{n-1}(2B+1)^{4(n-1)}}{\delta^{n-1}}
 (\gamma+t\gamma_\xi)^n.
\tag{13}
\]

The coefficient of `t` is

\[
n\gamma_\xi
 \left(\frac{4(2B+1)^4\gamma}{\delta}\right)^{n-1}
\le n\gamma_\xi q^{n-1},
\tag{14}
\]

which proves (11), including the original source convention allowing
slack in `q`. This proof does not infer coefficientwise inequalities
from an inequality evaluated at numerical `t`. It repeats the positive
tree proof in the polynomial majorant algebra. Summing
`sum_{n=m+1}^infty n q^{n-1}` gives (12) exactly. Finite-subalphabet
exhaustion and absolute convergence justify (10). Identification with an
actual differentiated infinite family still requires the common local
regularity/germ hypotheses stated in the source.

## 4. One Ward insertion and one ordered gauge response

Let `D_A` be one original coarse left-gauge derivative, with its full
variation of physical rows and normalized law. Suppose its complete
activity marks and the ordered mixed marks obey budgets `gamma_A` and
`gamma_{A,xi}` with exactly the support exponent in (9):

\[
|D_Aw_i|\le b_{i,A},\qquad
|D_AQ_\xi w_i|\le b_{i,A,\xi}.
\tag{15}
\]

The Hit sums of these majorants are at most `gamma_A` and
`gamma_{A,xi}`. The order is `D_A Q_xi`; the operators are never
commuted. In particular `D_A` also differentiates the gauge-dependent
coefficients of the odd transformation.

The complete mixed log insertion has two types of terms: both marks hit
one activity, or they hit two distinct **occurrences**. The rooted
`n`-occurrence price is at most

\[
n\gamma_{A,\xi}q^{n-1}
+n(n-1)\frac{4(2B+1)^4}{\delta}
       \gamma_A\gamma_\xi q^{n-2}.
\tag{16}
\]

The second term is zero at `n=1`. Sum the two exact geometric derivatives:

\[
\boxed{
\text{rooted price of }D_AQ_\xi\operatorname{Log}(R,w)
\le
\frac{\gamma_{A,\xi}}{(1-q)^2}
+\frac{8(2B+1)^4\gamma_A\gamma_\xi}
        {\delta(1-q)^3}.}
\tag{17}
\]

One obtains (16) by taking the coefficient of `ts` in the same positive
tree proof, now using
`gamma+t gamma_xi+s gamma_A+ts gamma_{A,xi}`. This also retains two
marks on different occurrences of the same physical label. It avoids a
separate uncontrolled conditional denominator.

For ordered gauge jets, assume **all the marked and unmarked anchored jet
prices** are supplied through the original `order`, at the stronger input
exponent `a+epsilon+delta`, with `epsilon>0`. The original unshuffle formula
then permits the total of at most `order` gauge derivatives to be
distributed among the whole cluster. Re-anchoring the whole cluster at its
root multiplies the bounds above by

\[
(2B+1)^{4\,\mathrm{power}\,\mathrm{order}}
\frac{(\mathrm{power}\,\mathrm{order})!}
     {\epsilon^{\mathrm{power}\,\mathrm{order}}}.
\tag{18}
\]

This reserve is separate from `delta` and from every reserve already used
in the October calendar. An additional reserved exponent `epsilon'`
gives the source-support decay factor
`exp[-epsilon' coverNumber(B,Y)]` when the marked source support is `Y`.
These are the same geometric payments as the original theorem.

## 5. The exact density and normalized-response interface

The pinned finite Ward identity follows by applying the odd variation to
the full Haar/Berezin integral; its source-link companion differentiates
all paths and every complementary Pfaffian minor. Apply that identity to
the exact normalized block with each original source insertion present.
Finite coefficientwise Fubini transports it without discarding any term.
The present local calculation becomes applicable once this **entire**
variation, including the varied averaging map and the normalized
tag/noise law, is expressed in the marked activity family of (9).
This is part of the exact physical supplier, not a consequence of a norm
bound. No disconnected response may be reintroduced when passing to
normalized observables.

Where the complete conditional denominator is invertible, an odd score
inserted on the left contributes exactly

\[
\langle (Q_\xi\log\text{density})\,\mathcal O\rangle
-\langle Q_\xi\log\text{density}\rangle\langle\mathcal O\rangle.
\tag{19}
\]

At a zero body use the undivided density identity, which remains polynomial;
(19) is not asserted there. The connected gas marks in (10) implement this
normalization combinatorially. Their normalizer is the same gas as the
unmarked action, rather than a separate absolute-Pfaffian model.

For the physical step, a joint supplier must therefore provide **one**
complete activity identity for (1), the scalar density as well, and the
marks produced by its exact Ward/kernel variation. The required budget is
(8), (9), and when coupling responses are needed, (15). The output
inequalities are then (12) and (17), at the same field domain, source radii,
support weights and parameter values. This is a concrete simultaneous
closure condition: decreasing the complete Ward mark decreases
the resulting Ward bound without altering the unmarked action budget.

The remaining physical estimate is the period-uniform local price of the
complete actual-law Ward mark, including mass tuning, the scalar-body
response, varied paths, and the October prediction/likelihood/noise terms.
The finite Ward identity supplies exact algebra; the present rooted
theorem supplies its connected combinatorics. Neither supplies
that missing interacting price. The unmarked and marked invoices must be
proved together on the same actual history before C15 is closed.

The local current and the thermal seam remain part of this Ward mark.
For the original antiperiodic parameter `f_x=exp(i*pi*x_0/N)`, its central
difference has multiplier `i sin(pi/N)`. At fixed physical time length
`L_0=Na`, the physical difference multiplier `sin(pi/N)/a` tends to
`pi/L_0`, not zero. No thermal-boundary restoration is inferred merely
by refining the lattice. A separate infinite-time limit or a localized
parameter with controlled boundary terms is required for that conclusion.

## 6. Reproducible finite scope

`verify_marked_local_ward.py` checks (5)–(7) in the full twelve-generator
algebra and independently compares the marked connected graph sum with
`Gas^{-1} Q_xi Gas` through four occurrences on a three-label overlapping
gas. It retains repeated labels, the signed connected graph coefficient,
all six Majorana pairs, and every exterior coefficient generated at that
order. It also checks the exact marked geometric tails and the finite
rooted bounds with rational input budgets. These finite checks support the
executed identities; the all-order estimate is the written proof above.

[cluster]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
