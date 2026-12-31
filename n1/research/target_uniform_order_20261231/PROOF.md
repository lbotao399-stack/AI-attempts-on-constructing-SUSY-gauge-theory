# The order of the quantifiers in Step 16

Work on an ordered compact set K with the Schwartz topology on tests
supported in K. Fix the arity and the field word throughout each estimate.
The index m is the outer index and n the inner cutoff index. “Eventually
in m, eventually in n” always permits the threshold in n to depend on m.
The target does not require every row to have exactly constant physical
period.

## Uniformity

Write p_s for the maximum of a finite list s of Schwartz seminorms.
For complex linear forms A(m,n) the following hypotheses are sufficient
and together necessary for `UniformBound` on K.

1. For each test f, the absolute readings are eventually bounded in the
   successive sense. The bound and both thresholds may depend on f.
2. There is one s such that for every sufficiently large m some finite
   B(m) bounds the whole row tail by B(m) p_s. The inner threshold here
   is independent of f. There is no bound on the growth of B(m).

The space of supported tests is closed. [TestSeries](TargetUniformOrder/TestSeries.lean)
and [TestComplete](TargetUniformOrder/TestComplete.lean) adapt the
[earlier completeness proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ca88572871536ec7c08fef36f7a02dd529bac094/n1/research/mass_gap_h1_native_point_transfer_20261228)
of guoshaoyang-pku to Lean 4.32, including the updated summability lemma.
This gives the Baire property on the closed space.

For a fixed controlled row m and bound b, the condition “for each
positive ε, eventually |A(m,n) f| ≤ b + ε” is
[closed](TargetUniformOrder/Closed.lean). The loss ε allows passage
from a nearby test using B(m). A countable union over integer bounds
and outer thresholds covers the space. Translate a slice with interior
and subtract. This gives a [single ball](TargetUniformOrder/Ball.lean)
and a single bound on it, with the inner threshold still dependent on f.

To remove this dependence, shrink the ball using one additional
derivative for each order in s. Arzelà–Ascoli applied to the finite
collection of jets on K gives [finite nets](TargetUniformOrder/Net.lean)
in p_s with centers in the ball. On each row choose the mesh in terms of
B(m). Take the maximum of the finitely many inner thresholds and use the
row estimate for the residual. Rescaling proves
[uniform_iff](TargetUniformOrder/Uniform.lean). Two successive limits imply
the first hypothesis on each ordered compact, so [lattice_iff](TargetUniformOrder/Limit.lean)
keeps the same regulators and removes the need for a separately supplied
period-independent constant.

## Oscillatory readings

The [response](TargetUniformOrder/Read.lean) is the original lattice
sum on a window times the positive Fourier character, in a fixed
Euclidean chart on the configuration space. A window need only equal
one on K in the [weighted criterion](TargetUniformOrder/Criterion.lean).
A common power p in the denominator (1 + ‖ξ‖)^p and a row bound on the
integral of the absolute weighted response suffice for the second
hypothesis above. Fourier inversion and Schwartz decay pay for the
weight. This argument uses no inverse of a lattice covariance.

[Scalar](TargetUniformOrder/Data.lean) gives another input that supplies
both successive limits. For every sufficiently large m the lattice
responses converge almost everywhere to T(m), with a polynomial majorant
uniform on that row tail and an exponent common to the rows. T(m) in turn
converges almost everywhere to the Fourier reading of an integrable
density agreeing with the target on K. The majorant for T(m) has a
uniform constant and may have a different exponent. Apply dominated
convergence twice against the transformed test.
[WindowReads](TargetUniformOrder/Window.lean) uses a single smooth
ordered cutoff. Euclidean smoothness supplies integrability on its
support. The [reassembly](TargetUniformOrder/Physical.lean) retains the
product of the target time factors.

## A countable set of probes

[Atlas](TargetUniformOrder/Atlas.lean) fixes a compact exhaustion and
dense sequences of tests from the upstream
[OneSequence](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/87a4bc7edd4cc822a08ee714a90d0248bde90756/n1/research/target_reconstruction_20261230/TargetReconstruction/OneSequence.lean).
The two [probe bounds](TargetUniformOrder/Controls.lean) have different
orders of quantification. The row bound controls all probes after one
inner threshold. A second bound has a common constant on the outer tail
and allows an inner threshold for each probe. First extend the row bound
by density and continuity of each finite lattice sum, then use it to
extend the second estimate with slack. The preceding uniformity result
applies. No limit of the probes at a fixed period is assumed here.

Also require successive closeness of each probe reading to its target
integral at every positive tolerance. For each m, [capture](TargetUniformOrder/Table.lean)
takes one strict inner subsequence for all arities, field words, windows
and probes. The compactness argument clips coordinates so it can keep
every eventually bounded coordinate without hypotheses on the others.
Uniform control extends Cauchy convergence to all supported tests.
The estimate on the Euclidean integral and density extend closeness.
These give the original two successive limits on the thinned arrays.
[countable_iff](TargetUniformOrder/CountableRoot.lean) therefore concerns
existence of arrays. It does not assert convergence along every original
row.

## Finite simultaneous tests

Enumerate triples (arity, label word, compact index). Give each triple
one [budget](TargetUniformOrder/Packets.lean) of orders and a nonnegative
constant C. At stage M a single positive-spacing, parity-preserving
[regulator](TargetUniformOrder/Regulator.lean) must have spacing less
than 1/(M+1), β at least M and physical period at least M. For the first
M+1 triples it must meet both conditions below.

* The first M+1 dense probes have absolute errors less than 1/(M+1).
* On a finite panel of tests the readings have norm at most C.

The panel depends on the regulator through V, the ceiling of the sum of
the absolute lattice amplitudes for that word. V can grow without bound.
Take the unit ball for the budget augmented by the zeroth and first
unweighted derivatives. Choose a [finite net](TargetUniformOrder/Panel.lean)
inside that ball in supremum norm with radius 1/(V+1). The exact
variation estimate pays at most one for the residual. Hence the panel
bound extends to the whole ball with constant C+1. All possible panels
belong to a fixed countable repertoire.

Given the original limit, choose the budgets first, then intersect
finitely many successive tails to find the regulator at each M.
Conversely, [all_tests](TargetUniformOrder/Backward.lean) proves convergence
for **any** sequence of successful choices. Repeating this sequence in
each row gives [the original limit](TargetUniformOrder/FiniteRoot.lean).
The equivalence assumes the specified Euclidean candidate. The choices
of dense families and nets are noncomputable. Every stage, common budgets
and exact comparisons with the target integrals are required. A finite
run or a floating-point fit cannot certify the hypothesis.

## Diagnostics

With the frozen inputs and Lean 4.32.0 the unmodified
[Paper.TargetTests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/formal/overlay/Paper/TargetTests.lean)
emitted 108 internal simplifier diagnostics about `Lean.Expr.appArg!` or
`Lean.Expr.appFn!` expecting an application. They occurred in
`sigma_adjoint` and `test_energy` (72 and 36 respectively).
The stock compiler returned zero. Turning on `LEAN_ABORT_ON_PANIC=1`
for those upstream proofs stopped elaboration. The verifier permits the
stock behavior only in that one upstream module and checks the messages.
It runs `leanchecker -v Paper.TargetTests` on the resulting module with
aborts enabled. That replay passed.

For a separate diagnostic run, use the build command in the
[README](README.md) with `--out proof161 --explicit-entries --fresh`.
The verifier first checks the frozen source. In the temporary tree alone
it changes two `simp` invocations to use the four explicit matrix entry
lemmas instead of `cons_val` and checks the resulting source hash.
The two theorem statements stay fixed. All modules built in this mode
with aborts enabled and no panic messages. The 66 local `.olean` files
and `Check.olean` were byte-identical between the two builds. The test
module itself differs. The two local object inventories can be compared before the
optional full replay finishes.
