# Distinct review of the complete weighted Wilson bounds and logarithmic current moment

28 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/admissibility_scope_4045`. Original Wilson–Majorana B08.3,
Issue 149, task `cliff40-15`, PR 166.

Author: `/root/relative_supplier_4045`; the coordinating `/root`
contributed the logarithmic-moment argument. I did not author either
the weighted theorem or that extension. My review requested explicit
domain and attribution statements, identified one symbolic-checker
comparison bug, and verified the final corrected proof. This is an
internal AI review, not external human refereeing or formal verification.

Scientific input:
`f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c`, tree
`7d5642d4f53426088881047563419bd075415484`.
Concurrent material inspected before acceptance:
`05ee770eb6127df1cf5a768a85c020b702102ccd`, tree
`ffbe61a4367612a602df753567a207897b51c82c`.

## 1. Decision and exact reviewed bytes

**Accept the stated bounded inequalities and logarithmic current-moment
bound. No actual sign or admissibility leaf is completed.**

The reviewed manuscript is
`resume4045-relative/weighted_wilson_source_transport.md`, SHA-256
`431675e366fa36bee3a6ba0686e9388f0a81b6299e4a97d336c18e9901c5996d`.
The exact frozen verifier and all nine source copies are bound in the
adjacent review receipt. Both complete immutable input trees were used
to verify the corresponding source blobs, not merely the author's
source-registry assertions.

The manuscript proves its equations (10)–(17) and (24)–(28), with
the announced complete representation domains and the declared
kinetic-centered presentation. The same Bessel tail and the joint
conjugated-Casimir spectrum had already appeared in the concurrent
packet and are explicitly attributed there. They receive no duplicate
novelty or credit.

The logarithmic bound for the actual complete current column is a
distinct bounded result. It is stronger than pointwise finiteness.
It does not prove the required uniform relative rate, the complete
Ward error bound, an endpoint sign, a common-zero exclusion or an
admissible tuned mass. The exact scientific score stays

\[
\frac{2021}{50}+0=40.42.
\]

## 2. Complete representation calculation and domains

The original one-link Wilson convolution has scalar eigenvalue
`2 exp(-beta) I_(n+1)(beta)/beta` in representation `n`, with all its
matrix coefficients retained. The original link derivative convention
gives Casimir eigenvalue `n(n+2)/4`.

For fundamental unitary multiplication, right differentiation adds
the fixed fundamental generators. Consequently the original Casimir
commutes with its unitary conjugate: its quadratic sum commutes with
every original right derivative, and the added matrices are constant
in the link variable. This commutation is strong on the complete
orthogonal sum of finite angular-momentum blocks. The two allowed
joint values correspond to `n+1` and, for `n>=1`, `n-1`.

Therefore the half-conjugated multiplication is the original unitary
multiplier times a positive function of the two commuting Casimirs.
Its squared singular-value ratios are exactly

\[
\frac{I_{n+1}}{I_{n+2}},\qquad
\frac{I_{n+1}}{I_n}.
\]

The opposite half-conjugation gives their reciprocals. This verifies
the manuscript's difference argument as well as its norm argument:
the difference from the original multiplier is the same unitary
multiplied by the square root of the ratio minus one. A singular-value
estimate alone, without this common unitary, would not have justified
that difference step.

The complete ratio inequalities yield the constant `1/beta` in (12)
with incoming weight `n+2`. For adjoint multiplication the allowed
shifts are `-2,0,2`; the upward two-step product is

\[
\left(1+\frac{2(n+2)}\beta\right)
\left(1+\frac{2(n+3)}\beta\right).
\]

The downward reciprocal product is smaller; their difference is

\[
\left(1+\frac{2(n+2)}\beta\right)
\left(1+\frac{2(n+3)}\beta\right)
-\left(1+\frac{2n}\beta\right)
\left(1+\frac{2(n+1)}\beta\right)
=\frac{8(\beta+2n+3)}{\beta^2}>0.
\]

This checks the adjoint weight in (13). All inverse link orientations
are covered using the corresponding left derivative convention.

The initial polynomial calculations extend to the stated weighted
domains by closure of the inverse convolution power. In particular,
convergence in the displayed graph norm gives convergence of the
half-conjugated images and places the intermediate vector in the
domain of the negative power. No inverse transfer is substituted.

Each original spatial plaquette uses four distinct links. A weight
for one link commutes with every other link multiplier, even though
the full ordered fundamental matrices need not commute. This proves
the product estimate by successive bounded factors. The four leaves
use twelve distinct links, and all eight oriented products retain
their coefficient `1/8`; the sum of their norm bounds is exactly one.
The statement is a matrix-valued spatial-clover bound. It does not
replace a temporal clover by a spatial multiplier or, without its
additional source contractions, become a bound for the full Ward mark.

## 3. Polar change of presentation and physical normalization

The manuscript now changes the complete canonically normalized
transfer and every marked source by the same polar unitary. Its
positive product has injective factors and dense range, so the polar
factor is unitary. Gauge equivariance makes it unitary on the complete
physical subspace as well. This gives exactly

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2}
\]

while preserving every original physical trace and complete marked
column. An unchanged bare Casimir in this presentation is not the
unitary transform of the old bare Casimir; the manuscript explicitly
retains this distinction. An unchanged fundamental multiplier here
likewise is not automatically the transformed original composite
insertion. No mass or coupling derivative of the presentation is
taken. Any later differentiated identification must include the
derivative of the polar unitary.

The original padding identity remains exactly

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2.
\]

All four original spinor outputs and both thermal arcs occur. The
fundamental multiplier estimate uses the entire two-dimensional
matrix index. Tensoring a complete column with `I_2` multiplies its
squared Hilbert–Schmidt norm by exactly two. That factor occurs in
both weighted and unweighted norms and is correctly accounted for
in (17). The physical input includes every physical state; the
possibly charged output is normed in the full gauge-function space.
No charged insertion is falsely labeled a physical observable.

One ordinary kinetic-centered transfer already maps into every fixed
link-derivative domain. This follows from the complete Wilson
coefficient decay and bounded middle density. Since `(t-4)/2>=4`
on every admitted period, one can factor off that transfer even when
the remaining transfer power is fractional. Hence the moment is finite
for even and odd admitted periods, with no representation cutoff.

## 4. Independent check of the new logarithmic-moment proof

The sharper tail is a concurrent inherited result. I independently
checked the inequality used here. Pairing the integral at opposite
arguments makes the adjacent Bessel ratio the expectation of
`x tanh(beta x)` on `(0,1)`. This function increases while the
reweighting `1-x^2` decreases. The full double-integral covariance
is strictly negative, so the adjacent ratio decreases with its index.

The indexing matters. The recurrence to use for the upper bound is

\[
\frac{I_{n-1}}{I_n}
=\frac{2n}{\beta}+\frac{I_{n+1}}{I_n},
\]

which gives

\[
\left(\frac{I_{n+1}}{I_n}\right)^2
+\frac{2n}{\beta}\frac{I_{n+1}}{I_n}<1.
\]

Multiplying the resulting bounds gives exactly the concurrent tail
used in the manuscript. Its two supremum branches have the constants

\[
\max_{x\ge0}x e^{-\epsilon x^2/(8\beta)}
=2\sqrt{\frac{\beta}{e\epsilon}},
\qquad
\max_{x\ge0}x e^{-\epsilon x/8}
=\frac8{e\epsilon}.
\]

The additive two in `n+2` supplies the stated estimate (23d) on
the complete convolution, with the untouched links having norm at
most one.

The canonical density bound in (24) retains every occupation. There
are `6N^3` complex modes and `||A_can||<=3`; hence each exterior
pairing exponential has norm at most

\[
\exp\!\left(\frac12\,6N^3\cdot3\right)=e^{9N^3}.
\]

The middle canonical factor has norm at most `(m+7)^(6N^3)` because
its eigenvalues are products over all possible unoccupied modes and
`m+7>1` throughout the original cap. Thus the exact kinetic-centered
form inequality is

\[
0<T\le e^{18N^3}(m+7)^{6N^3}K.
\]

Positive fractional-power monotonicity is applied only for
`0<epsilon<=1`. It gives the range factorization with the correct
half exponent,

\[
\left\|K^{-\epsilon/2}T^{\epsilon/2}\right\|
\le[e^3(m+7)]^{3N^3\epsilon}.
\]

The range inclusion follows from the corresponding positive quadratic
form inequality: `T^(epsilon/2)` factors through `K^(epsilon/2)` by
a bounded operator with that norm. This supplies the actual domain
for the inverse power. An integer-power order inequality or a
commutation of the density with the convolution is never used.

The next step applies this bound to each entire current column.
The sum of its squared norms as a function of the left transfer
exponent is an integral of a positive power against the complete
positive spectral measure. Hölder makes its logarithm convex.
This proves (26) for the sum of all four columns, irrespective of
whether transfer eigenvalues are below or above one, and without
commuting a source with the transfer.

The bracket in (27) is nonnegative because the removed left power
has norm at most the same density constant to power `t-4`. This
exactly compensates any negative contribution from the logarithm
of the ratio of the two column norms. The auxiliary choice of
`epsilon` is therefore allowed.

Finally, `(2+x)^2<=8+2x^2` and the sum bound for the maximum of the
two positive squares yield precisely the constants `8e`, `8 beta`
and `128/e` in (28). The whole logarithmic bracket occurs in both
terms, and no factor `N^3 Z_N` or source normalization is dropped.

The norm in the numerator of the logarithm has its left thermal
arc removed; it is the exact displayed operator norm used in the
interpolation. It is not silently identified with the original
same-period current correlation. Its presence and the volume term
are explicit, so the final estimate has a logarithmic signal loss,
not an unconditional small relative error.

## 5. Concurrent overlap and acceptance boundary

The concurrent proofs were read at their exact new tree before this
decision. Their roles are distinct:

| Result already available at a pin | Relation to the reviewed result |
|---|---|
| Exact Wilson eigenvalues and recurrence at `f3692cd` | Imported kinetic data |
| Decreasing Bessel ratio and identical full tail at `05ee770`, kinetic equation (9) | Concurrent prior result; no new tail claim |
| Joint conjugated-Casimir eigenvalues at `05ee770`, acceptance equations (21)–(23) | Concurrent prior structure behind the weighted half-conjugations |
| Full commutator bound `4/beta` and quarter-power bound `12/sqrt(beta)` at `05ee770` | Existing complete kinetic estimates; the reviewed half-conjugations and clover products extend this calculation |
| Uninserted same-period Dirichlet moment at `05ee770`, acceptance equation (25) | Does not already give the source-normalized logarithmic current moment |
| Full quadratic temporal-clover remainder and its exact color trace at `05ee770` | Retains intervening source derivatives, kinetic scores and charged intermediate factors; the new moment does not control it automatically |
| Concurrent fixed-period current time-loss bound | Different from the one-arc Hilbert–Schmidt interpolation used in (26) |

The new bound therefore does not fill the actual smallness condition
in (19). It also does not identify the whole four-step Ward mark
with the single multiplier difference in (17). The full product,
Bianchi, force, Wilson, cubic and source/normalization terms must
still be compared on the same original law.

In particular the theorem proves none of the whole open children:
negative-side original numerator signal, positive-side signal on
the same ordered search, or actual admissible critical masses or
sufficient scaled residuals. It does not establish a nonempty common
critical search, exclude `tau_1=tau_2=0`, or choose one fixed `K_0`.
The `K_0=1` case is also open. A prescribed physical output coupling
cannot be omitted. No three-hundredth refinement or score increase
is justified by this review.

## 6. Executed verification and preserved failure

I independently ran the frozen author's verifier. It passed all
**five primary grouped checks** and **nine separate source-hash
checks**. The latter are provenance checks and the reviewer replay
is not added to the primary scientific count. The executed command
and full output are in the adjacent receipt and replay file.

The first draft replay had failed because a factored SymPy expression
was compared structurally with the same expression in expanded form.
An independent simplification gave exact zero for their difference.
The author corrected that assertion; the final frozen replay passes.
The failed command and diagnosis remain in
`weighted_wilson_first_replay_failure.json`.

The finite checks evaluate the explicit algebra, representation
multiplicities, full clover words, source padding and scalar constants.
They do not replace the arbitrary-representation analytic proof,
fractional-power range argument or full-source Hölder proof, and do
not evaluate an original compact Wilson integral.

No canonical file, criterion, weight or score was changed by this
review. Signed: ChatGPT, GPT-6 Astra Pro,
`/root/admissibility_scope_4045`.
