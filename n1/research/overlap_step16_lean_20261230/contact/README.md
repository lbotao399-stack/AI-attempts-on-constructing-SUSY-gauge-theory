# Step16 contact-locality and scalar remainder payment

**Status:** local compiled auxiliary suppliers; not a finished Paper step, not a
GitHub submission. Human operator Renko6626, native inherited-model Dot subagent.
No Codex or remote modifications.

## Pinned prior work

- Main 55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d; written
  `n1/research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md`
  blob 6e9b4c707fe61b3e652d119cd70eb058fc749b41, §§2–5, especially (6) and (8)–(9).
  `overlap_schedule_limits_dec26.md` blob 6cb1cb6755310124994ad9b99596bf95b2c66336,
  §§4–5, eq. (11). Existing sources are not modified.
- Owner #1639 bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c;
  `formal/overlay/Paper/Target.lean` blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a.
  Actual `Paper.Space := EuclideanSpace ℝ (Fin 4)` line 70;
  `Paper.latticeCorrelation` line 74; `Paper.TimeOrdered` line 244.
- Lean 4.32.0; Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997; shared
  donor project flat-assembled, not a new mathlib cache.

## What has been compiled

### ContactTaylor.lean

In Products §4 (8), use every argument equal to one physical central site z.
For nonnegative integer weight w and short lift allowed,
(W_s^{loc}(\Phi)=W_s(\mathsf T_{w,z}\Phi)), with no projection onto field
coordinates for levels below the fixed reference. `jointTaylor` uses the
joint Fréchet differential on the entire tuple, sums orders 0..w, and divides
the repeated direction evaluation by n!, i.e. total (not per-slot) degree.

- `jointTaylor_eq_zero`, `product_jointTaylor_eq_zero`: if the joint
  closed support excludes the full diagonal at z, every derivative vanishes.
  For a product of the marked-slot profiles this follows as soon as one
  slot has support not containing z. This is derived via a genuine open
  neighborhood from the excluded slot, not from a pointwise zero value.
- `localScalar_eq_zero_separated`, `scalarSum_eq_zero_separated`: short
  lift boolean and *the original* W retained with only W(0)=0; all contact
  terms (finite sum of roots/levels) crossing two disjoint closed supports
  vanish exactly. W can be derivative-sensitive, since the polynomial is
  identically zero. No globally linear extension on arbitrary nonsmooth
  functions is imposed. No positivity, subword division, or extra normalization.
  Odd set / negative degree: original prescription takes no scalar subtraction.
  The implemented operation is the even nonnegative-weight branch.
- `jetEvaluation`, `diagonalJets_eq_zero_off_diagonal`: all finite sums
  of same-root joint derivative contacts of arbitrary order with complex
  coefficients are actual Schwartz continuous-linear functionals, with
  bounds by Mathlib's precise Schwartz seminorm (0,n). At order zero this
  includes point evaluation. No arbitrary extension across a diagonal is proved.
- `contact_ambiguity` and `strictTime_contact_ambiguity`: exact adversarial
  obstruction. For any candidate joint tempered functional T, and any c≠0,
  T+c·δ_(z,...,z) differs on a compact smooth test whose value at that root
  is 1. It agrees on *all* tests whose closed support excludes the root.
  For k≥2 all strict-time support tests exclude it (specialize time(x)=x 3
  on the actual Paper.Space, use i<j, and the support clause of TimeOrdered).
  Thus the convergence currently phrased on Paper.TimeOrdered cannot alone
  certify the prescribed coincident extension. A contact prescription and
  common bare source comparison are genuine extra proof requirements. This
  is not a counterexample to the physical construction; it only rejects a
  deduction from separated test values alone.

### CoverRemainder.lean

Formalizes the numerical assembly of Products §4 (6),(8),(9) with the actual
variable-ratio scale M=M_(0,s), not a fictitious single-ratio RG.

- `nonlift_remainder_bound`: if no lift, a lower diameter bound
  δ ≤ (1+n)ρ means a direct constant bound can be paid by the same
  ((1+n)ρ)^d factor, with fixed δ^-d.
- `finiteHistoryCoverRemainder`: retain dependent root sets A_n and
  all histories at each root, signed coefficient a_(n,r,h) and residual
  profile b_(n,r,h). With the root count ≤ B M^4(1+n)^4,
  per-root absolute support cost ≤ A·weight(n), bound
  |b| ≤ (1+n)^d ρ^d, and spent-cover moment
  ∑_n weight(n)(1+n)^(d+4) ≤ C, derive
  |∑ a⋅b| ≤ B M^4 A ρ^d C. No positive physical expectation is required.
  `finiteCoverRemainder` is one-history special case.
- `exponent_cancel`, `exponent_pay`, `finiteHistoryScalePayment`:
  d=w+1, A in preceding per-root bound replaced by A M^(w−4+1/20),
  ρ=b²/M, exactly produces M^(-19/20) b^(2(w+1)).
  Assume actual fixed-list growth b^(2(w+1)) ≤ D M^(1/20) (Products
  §3 from Integration (3)–(4)); result B A C D M^(-9/10).
  If pointwise residual estimate carries constant K, include K in A or
  rescale normalized residuals. No local per-scale constants are assumed
  uniformly bounded across all word lengths.
- `exponent_pay_negative`: w≤−1 integral gives M^(w+1/20)≤M^(-19/20)
  without Taylor subtraction.
- `schedule_tail_bound` derives geometric bound directly from M_j≥1
  and actual variable-ratio M_(j+1)≥3M_j. `scalarComparisonTail` precisely
  assembles ∑_{s<t} M_s^(-9/10)ω_s + ∑_{s≥t} M_s^(-9/10) ≤ C M_(t−1)^(-1/20)
  for t≥1 via a shift of index in the theorem. The common factor is
  ω_s=M_s^(1/20) M_(t−1)^(-1/20); denominator constants 1−3^(-17/20)
  and 1−3^(-9/10) explicit, positive. All finite tails arbitrary length.
  For the history difference estimate use the exact same fixed roots and
  support shifts as the aligned record; not a proof of that alignment.

## Missing scientific inputs / do not claim Step16 complete

1. Need a checked equality of the original W_s raw scalar readout to the
   history/slot decomposition and real derivative-weighted costs in (6),
   and original microscopic latticeCorrelation with marked field
   renormalization, local scalar counterterms, graded nilpotent source signs,
   and one common partition function. Current latticeCorrelation's formula
   alone has no explicit arbitrary joint contact subtraction. No bridge
   supplied merely from an abstract CLM or abstract history sum.
2. Need the actual pointwise controlled Taylor remainder for derivatives
   on each cover, with its physical support diameter, profile norms and
   short-lift sheet/sign conventions (Products §4, not inferred from a
   Taylor theorem of arbitrary functions). The direct multidimensional
   integral-remainder theorem exists in pinned Mathlib:
   `map_add_eq_sum_add_integral_iteratedFDeriv` in TaylorIntegral.lean,
   not built in this local dependency target. Its pointwise value bound
   will still need the derivative remainder argument. Finite polynomial
   locality and scalar payment here do not claim this missing supplier.
3. Need count of actual roots near the given support B, the weight moments
   of the unmarked real law (including spin signs and seam choices),
   fixed-list scale growth, and difference of supports/costs for retained
   and physical starts. These are explicit premises in the finite payment
   theorems. No owner proof branch altered, no target score increase.
4. Need nilpotent exponential compatible subset prescription and subsequent
   RG/limit assembly: Products §4 states factorization across disjoint
   groups in combined even algebra. The exact vanishing of all violating
   local terms above is one required algebraic supplier, not itself the
   full factorization of the physical source polynomial.

## Verified receipt

Commands (from issue1655-review/flat-assembled):
```sh
export PATH=$LEAN_432_BIN:$PATH
set -o pipefail
lake env lean ../step16-prep/contact/ContactTaylor.lean 2>&1 | tee ../step16-prep/contact/build.log
lake env lean ../step16-prep/contact/CoverRemainder.lean 2>&1 | tee ../step16-prep/contact/cover-build.log
```
Both EXIT 0; warnings on deprecated names and unused section variables only.
Sixteen explicit `#print axioms` reports contain only propext,
Classical.choice, Quot.sound. No sorry, admit, new axioms. No external changes.
