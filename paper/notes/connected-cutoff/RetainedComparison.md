# What remains after comparing retained vacua

Fix the retained cell \(a\), a bound \(D\) on the absolute last kernel
penalty times its coupling, and write \(A=2D\,\#\mathrm{Edge}\) on its
fine links. The absolute integral of the inserted source divided by
the absolute vacuum integral is bounded by \(M\). In the case of a
column at distinct sites one can take the diagonal budget in
[GoldColumn](GoldColumn.lean).

## Continuous representatives

The retained law has a continuous normalized vacuum density \(Z\)
and a continuous representative \(F\) of the insertion divided by the
vacuum. The unmarked and marked expectations are respectively
\(\int Z=1\) and \(\int Z F\). [GoldVacuum](GoldVacuum.lean) and
[GoldCompact](GoldCompact.lean) prove
\[
 e^{-A}\le Z\le e^A,\qquad \mathrm{Lip}(Z)\le A e^A,\qquad
 \|F\|_\infty\le e^{2A}M,\qquad
 \mathrm{Lip}(F)\le 2A e^{2A}M .
\]
Only the last step needs the pointwise kernel estimate. Earlier steps
use preservation of the vacuum integral and the \(L^1\) contraction
in [GoldNorm](GoldNorm.lean). At fixed \(a,D,M\) the representatives
lie in compact sets for the uniform norm. The two representatives can
be extracted on a common subsequence.

## Two trajectories

For two normalized vacua the difference of expectations splits exactly as
\[
 \int Z F - \int Z'F'
   = \int (Z-Z')F + \int Z'(F-F').
\]
[GoldAgreement](GoldAgreement.lean) proves that agreement against
every fixed continuous test implies uniform convergence of the density
difference. [GoldPast](GoldPast.lean) gives a countable family of
sufficient tests. [GoldFields](GoldFields.lean) identifies sufficient
conditions using normalized fields on elected trajectories.

[GoldMonthComparison](GoldMonthComparison.lean) applies this estimate
to a sharp trajectory and a smooth one with summably close couplings
along the refining meshes specified there. The Wilson shift is taken
at the microscopic end. Assuming the stated past vacuum comparisons,
for each \(\eta>0\) the first term is bounded in absolute value by
\(\eta\) times the sharp diagonal budget at all sufficiently fine
meshes. The threshold works simultaneously for all orders, distinct
positions, labels, mixing matrices and positive source scales. A bound
on the budgets themselves is needed to infer an absolute vanishing
error from this relative estimate.

The second integral is independent work. Under uniform budgets on
both sides, [GoldMoving](GoldMoving.lean) gives the criterion that
every joint cluster point have zero integrated insertion difference.
Agreement on a countable dense family of retained links suffices.
The physical field identifications and the vanishing residual on the
same elected trajectories are open. No uniqueness of the physical
continuum state is inferred from vacuum compactness.
