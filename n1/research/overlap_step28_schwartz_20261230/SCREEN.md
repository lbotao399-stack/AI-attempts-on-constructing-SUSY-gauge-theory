# Testing the Ward equations at four orders

[Construction](CONSTRUCTION.md) · [Normalized coefficients](CALIBRATION.md) · [Estimator](ESTIMATOR.md) · [Conservation](MIXING.md) · [Vacuum reduction](WARD.md) · [Verification](VERIFY.md)

The extra Ward measurements can be restricted to **orders 2, 3, 4 and
6**. There are two different statements. All declarations below are in
`ChargeLimit.Screen`.

* [`exact_criterion`](ChargeLimit/ScreenShort.lean) is equivalent to
  `Paper.SuperYangMills`. It uses signed limits at **all** orders and
  a probability law on scalar tables. Almost every table must pass
  `RunningData` and one normalized Ward test `Point`. The coefficients
  can vary between sectors. `point_congr` proves that agreement of
  two tables on ordered tests at just those four orders preserves
  `Point`.
* [`criterion`](ChargeLimit/ScreenTarget.lean) concerns the
  **common-coefficient route**. Under the stated separated
  short-distance comparison it is equivalent to the existence of
  some triple in `WardLimit`. All-order sampled reconstruction, local,
  spectral and vacuum bounds are separate inputs. The extra condition
  is strict positivity of one scalar from finite signed measurements
  on four open patches. See `Pass.construct` for the implication to
  the article target. This route imposes extra hypotheses on the law.

The [one-field argument](ONEFIELD.md) gives another version which
derives the spectrum, using the same four orders and arbitrary
Gaussian rational trials in small batches.

## The vacuum tests and their degree

At a triple $p=(z,y,w)\in\mathbb C^2\times\mathbb R$ with $w>0$,
reserve one entry for the real clock reading. For every countably
sampled profile use the **empty** ket and the following rows of
[`Ward.equation`](ChargeLimit/WardWords.lean). The reading is the
real part of the Gram diagonal. Each basic strength label has ordered
indices $\rho<\sigma$. Both scalar bilinear labels are basic.

| Row | Components retained | Lengths in the residual | Orders in its square |
|---|---|---|---|
| Divergence | $0,2$ | 1 | 2 |
| Variation of either bilinear | $0$ | 2 and 1 | 4, 3, 2 |
| Mixed algebra on every basic field | $(0,0)$ | 3 and 1 | 6, 4, 2 |
| Same-hand algebra on every basic field | $(0,0)$ | 3 | 6 |

The clock has order two. [Exact word grades](ChargeLimit/ScreenRaise.lean)
handle the conjugation matrix, mirrored smears and both nested signs.
The two- and three-letter pieces occur in **different** equations.
[`supported`](ChargeLimit/ScreenOrders.lean) and
[`same_error`](ChargeLimit/ScreenClip.lean) exclude any fifth-order
cross term, even for a formal moment list with no positivity.

On a Wightman sector, locality and vacuum separation turn each
vanishing norm into an operator equation. The two spin entries for
conservation, the trace, polarization and strength antisymmetry then
give every equation. See [`full_operators`](ChargeLimit/ScreenSector.lean).
On a [bounded aggregate](ChargeLimit/ScreenLaw.lean) use its
disintegration into Wightman sectors. The nonnegative clock and
squares pass to almost every sector simultaneously. These steps use
the spectrum. They must not be used to establish that spectral
hypothesis from these tests alone.

There is also a [two-stage option](ChargeLimit/ScreenPairs.lean).
Use the canonical six-reading triple and check the [pair condition](MIXING.md)
on the original two-point rows. At rank at most one Cramer's
numerators cancel in every divergence, even before invertibility is
known. Only the clock, the single action, the two algebra rows and
nonvanishing of $w$ remain. See `pair_iff` for the precise hypotheses.

## One finite statistic on four patches

For each permitted $k$ take a [patch](ChargeLimit/PatchSampling.lean)
meeting the open time-order chamber. At stage $(N,n)$, with resolution
$N$ and cutoff $n$, form the [coefficient estimate](ESTIMATOR.md)
$p_{N,n}$ from orders two and three. For each needed word of length
$k$, use a [finite stencil](ChargeLimit/ScreenPanel.lean) on its
patch with the original signed finite correlations at **that same**
cutoff. Set other word values to zero. The weights are chosen by a
density theorem. Their existence gives neither a numerical algorithm
for finding the weights nor error bars.

Enumerate the clock and selected vacuum readings by $j\in\mathbb N$,
allowing repetitions. Write $r_j$ for their values on this finite list
with the current estimate. Use
\[
 d_{N,n}=\sum_{j<N} 2^{-j}\frac{|r_j|^2}{1+|r_j|^2},\qquad
 b(p)=\min\!\left(w,\frac1{1+\|p\|}\right).
\]
The triple norm is the maximum of the three component norms.
Take the supremum of zero and all thresholds $t$ satisfying

> For every $\epsilon>0$ there are arbitrarily large $N$ with
> arbitrarily large $n$ for that $N$ such that
> $b(p_{N,n})\ge t$ and $|d_{N,n}|<\epsilon$ simultaneously.

This is [`value`](ChargeLimit/ScreenValue.lean), in $[0,1]$.
Lean's `nested` filter implements the displayed order of the
quantifiers. An isolated sequence tending to infinity in both
coordinates need not satisfy it. `value_local` shows that patch
choices at every other order are immaterial for this statistic.

### Why positivity suffices

A positive threshold confines the coefficients to a compact set
with $w$ bounded away from zero. [`Achieves.extract`](ChargeLimit/ScreenExtract.lean)
gives one finer nontrivial filter along which both the triple and
the residual converge, the latter to zero. The [linear stencil limit](ChargeLimit/ScreenPanel.lean)
is valid along every such filter. [Moving insertions](ChargeLimit/ScreenEquations.lean)
and [Gram sums](ChargeLimit/ScreenGram.lean) converge because each
fixed row uses a fixed finite set of words, despite the varying
coefficients. Finite Gram matrices may be indefinite. The geometric
majorant controls the growing subtotal. Thus [`cost_limit`](ChargeLimit/ScreenScore.lean)
identifies its limit with the full series at the limiting triple.
The series vanishes exactly when every row vanishes. The unused
orders can be restored before applying vacuum separation.

### What success forces

Given an interacting common charged law, put
$p_*=(\bar w z/|w|,\bar w y/|w|,|w|)$ for its normalized triple.
The [full nested limits](ChargeLimit/ScreenReading.lean) are
$p_{N,n}\to p_*$ and $d_{N,n}\to0$. Moreover
$\mathrm{value}=b(p_*)>0$. Under the bounded-limit and separated
comparison hypotheses, the number is independent of the test library
and all patch choices, including when it is zero. These assertions
follow from `evaluate`, `Pass.full` and `independent`.

The theorem isolates a condition on the actual signed correlation
sequence. Establishing the all-order bounds, the separated comparison
and positivity of this statistic for a construction remains open.
