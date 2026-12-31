# One displacement, one period sequence and the measured Ward tests

[Guide](README.md) · [Vacuum selection](SELECTION.md) · [Measured sign](MEASURED.md) · [Flat readings](FLAT.md) · [Gap induction](GAPS.md) · [Single currents](BRIDGE.md)

[`Period.simultaneous_ae` and `simultaneous_exists`](ChargeLimit/PeriodCommon.lean)
take the analytic trials, matched volumes, a `Supply` and any countable
list of ultraviolet offset schedules $l_j(i)$. For almost every accepted
displacement $x$ in the interval there is **one increasing sequence of
period indices** $i_k$ with the conclusions below for all $j$.
An existence version includes nonemptiness of the interval. The null
set may depend on the list. Neither the displacement nor the period
indices depend on $j$ after the list has been specified.

* In the boxes $(i_k,l_j(i_k),x)$ the deficit and $(k+1)|E_k|$ stay
  bounded. The limiting energy and outward flux vanish.
* The actual current measurements, Gram entries and scalar Ward
  readings have joint limits, with one limit system per schedule.
  The list of Gram probes remains total. The Ward readings vanish at
  **every** distinct configuration. All positive-time adjoint relations
  and both the differential and the difference tests for the spectrum
  hold on this limit space.
* Even **before** the last extraction, on *any* sequence satisfying
  `Selected` at such a displacement, [`Supply.full`](ChargeLimit/PeriodSources.lean)
  gives uniform convergence of each Ward reading to zero on every
  compact subset of the distinct configurations. Also for every
  fixed pair of finite word sums the reflected current defect tends
  to zero at each positive gap. For $\|a\|\le t$, $t>0$, and each
  fixed $u$, the positive part of
  \[
     \|S(t,a)u-S(t,0)u\|_k-\|u-S(t,0)u\|_k
  \]
  tends to zero. Here $\|v\|_k$ is the square root of the real part
  of the measured diagonal at $v$. The Gram matrices themselves can
  have multiple cluster points. If any conclusion failed on a tail,
  [extracting inside the bad set](ChargeLimit/PeriodFull.lean) would
  contradict it.

## What the assertion costs

A [frame](ChargeLimit/PeriodSeries.lean) contains a current meter, a
sesquilinear form $M_k$ on the formal positive-side words $D$, a
complex table $F_k$ of Ward readings, and time-cap and spatial-side
readings for each sampled flat configuration and each of its real
components. This is a space of proposed observations. No existence
of these estimates for the signed gauge ensemble has been proved.

Specify common representative shifts $S$, a formal action $q$, the
spatial axis for the induction, a graded set of legs, a list $r_j$ of
Gram probes and a map $J(R,h)\in D$ representing the current with
radius $R$ and smooth positive-time test $h$. Use countably many
Ward labels at each arity. The [`Supply` hypotheses](ChargeLimit/PeriodSources.lean)
have three distinct ranges of quantification.

1. For the sign argument use [`Sources` and `Upper`](MEASURED.md).
   In particular this includes subsequences with **moving**
   displacement at bounded deficit. A sign test confined to the
   displacement eventually selected would be circular.
2. At a fixed accepted $x$, on each increasing period sequence with
   `Selected` for its one schedule, require the following bounds.
   + Each fixed pair of words eventually has a positive Hermitian
     two-dimensional Gram form, with *all* complex coefficients on
     that plane. The threshold can depend on the pair. Bound the
     norms of the $r_j$ individually on tails. For each $u\in D$ and $\epsilon>0$, some
     $r_j$ must satisfy $\|u-r_j\|_k<\epsilon$ eventually.
     The [two-plane estimate](ChargeLimit/PeriodPlane.lean) supplies
     Cauchy–Schwarz, the triangle inequality and the missing bounds
     for other words. [Extract on probe pairs](ChargeLimit/PeriodCauchy.lean)
     and approximate one entry at a time. [`GramTest.limit`](ChargeLimit/PeriodGram.lean)
     constructs the limiting form, positivity and totality.
   + For each arity and label, bound the readings on a countable
     dense subset off the diagonals, one point at a time. Around
     each distinct tuple $X$ and for every $\epsilon>0$, some
     relative neighbourhood must eventually satisfy
     $|F_k(Y)-F_k(X)|<\epsilon$ throughout it. Discontinuous mesh
     functions are allowed. [The oscillation argument](ChargeLimit/PeriodVariation.lean)
     and [countable extraction](ChargeLimit/PeriodCompact.lean)
     give a continuous limit locally uniformly on the distinct
     configurations. [`Panels.extract`](ChargeLimit/PeriodTable.lean)
     does this simultaneously for every label.
3. On each such sequence allow **one** further increasing extraction
   with `MeasuredTests`. Use [`Measured`](ChargeLimit/MeasuredSign.lean)
   with the spatial current sides and the same energies. In addition
   to the algebraic generation, grading and commutations of [the gap
   argument](GAPS.md), check the following numerical identities and
   estimates.
   + [Shifts](ChargeLimit/PeriodShifts.lean) require vanishing
     adjoint and composition errors, the subexponential growth test
     and return to the identity. Test the [time and spatial slopes](ChargeLimit/PeriodCalculus.lean)
     by the finite difference minus the proposed insertion. For
     each tolerance choose the increment sufficiently small, then
     at that fixed nonzero increment take sufficiently large periods.
     [`slope_iff`](ChargeLimit/PeriodSlope.lean) proves both directions
     given pointwise convergence. No uniform interchange of a limit
     and a derivative is used.
   + Test [permutations and the quarter turn](ChargeLimit/PeriodSymmetry.lean)
     with vanishing errors. The rotation coefficients may vary with
     the period if they are Cauchy. Use the [joining](ChargeLimit/PeriodJoin.lean)
     and [cutting](ChargeLimit/PeriodCut.lean) discrepancies on the
     same entries and table. At the cut the two legs are fixed while
     the gap varies. The spatial derivative insertion requires a
     finite sum with Cauchy coefficients independent of the gap.
   + Compare the current meter to the diagonal of $J(R,h)$.
     For each orientation compare a word norm and the real part of
     the mixed Gram entry with the corresponding smooth readings.
     A real calibration factor $w_0$ multiplies the mixed entry.
     [`ReadsGram.matrix`](ChargeLimit/PeriodMixed.lean) evaluates
     positivity on $xw_0 J+yB$ for the tested word $B$, so the
     current coefficient is $w_0^2$. This supplies both reflected
     matrices used on the time slice.
   + On a [fixed countable dense subset of simultaneous distinct
     configurations](ChargeLimit/PeriodSamples.lean), do this for
     the two real components. Supply the continuity, two-sided
     growth and remote derivative estimates of [the flat proof](FLAT.md).
     The [finite balance](ChargeLimit/PeriodBands.lean) is the component
     plus the caps minus the sides tending to zero, with the two
     measured terms converging to the indicated weak integrals.
     Only afterwards take the large spatial radius. Extend vanishing
     within the simultaneous distinct set by continuity. There is
     no test at a point collision.

[`Record.result`](ChargeLimit/PeriodResult.lean) performs the gap
induction using exactly these joint limits. Finally
[`Supply.synchronize`](ChargeLimit/PeriodCommon.lean) uses the
[tail relation](ChargeLimit/DiagonalRuns.lean) to retain every
already obtained limit on a single diagonal. This includes the
uncountable collection of word pairs, gaps and compact sets.
The physical current comparison and the signed short-distance
estimates are separate conditions.
