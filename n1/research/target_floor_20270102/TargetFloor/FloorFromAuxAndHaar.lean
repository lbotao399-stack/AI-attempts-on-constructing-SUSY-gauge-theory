import TargetMagneticSupport.Floor
import TargetReconstruction.Statements.AuxiliaryTwist
import TargetReconstruction.Energy.Slope.ThreeLines

/-!
# Closed, non-circular reductions for `Schedules.Estimates.floor`

This module proves conditional, non-circular reductions targeting the exact
`floor` clause of `TargetReconstruction.Energy.Schedules.Estimates`:
```lean
∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
  Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re
```

Nothing here assumes selection, zero vacuum energy, or any unproved estimate.
Every open physical or analytic input remains an explicit hypothesis:

* **Route 1 (Auxiliary twist comparison, `AuxiliaryTwist.lean`)** —
  `TwistCompared P aux` is *pointwise* in `δ ∈ Icc P.lo P.hi`, whereas `floor`
  allows `y` to depend on `(l, i, N)`. We expose both exact theorems cleanly:
  - `floor_of_twistCompared_and_auxLower_finset` (and its fixed-`y` corollary
    `floor_of_twistCompared_and_auxLower_fixed`) use the exact upstream
    `TwistCompared P aux` hypothesis with no strengthening.
  - `floor_of_uniformTwist_and_auxLower` handles a moving coupling `y(l, i, N)`
    from the explicitly named uniform-in-`y` comparison `UniformTwistP P aux`.
  Note that `AuxiliaryTwist` (`|auxiliaryP| ≤ auxiliaryA`) is an *upper* bound
  used for `twist` and is not required for the lower bound `floor`.

* **Route 2 (Cumulant / free-energy lower bound + `TargetMagneticSupport.strict`)** —
  Since `TargetMagneticSupport.strict` gives `0 < partitionP N c β` for every
  finite `N`, cutoff `c`, and real `β`, `Real.log (partitionP ...) - u` is
  strictly well-defined and finite everywhere, yielding an exact equivalence
  `floor_of_cumulant_freeEnergy_iff` (and `floor_of_cumulant_freeEnergy`,
  `floor_of_raw_freeEnergy`, plus the `β = 0` bridge `floor_of_origin_freeEnergy`
  via `TargetMagneticSupport.anchor`).

* **Route 3 (Uniform Haar neighborhood volume lower bound)** —
  Extends `#2879` (`TargetMagneticSupport` fixed-`N` strict positivity) and
  `TargetReconstruction.Twisted.Nonneg` (`partitionP_nonneg`) to a uniform-in-`N`
  exponential lower bound using the exact `Paper.Target` / `gaugeMeasure (N * 2)`
  normalization (`partitionP_eq_integral_amplitude`, `partitionP_integrand_eq_of_factor`,
  `partitionP_ge_of_haar_set`, `partitionP_ge_of_nonneg_factor`,
  `floor_of_haar_neighborhood`, `floor_of_haar_neighborhood_of_factor`,
  `floor_of_haar_neighborhood_parts`, and the product-cylinder bound
  `haar_cylinder_ge` / `floor_of_haar_cylinder` displaying the exact fine-lattice
  link count `4 * (2N)^4`).

* **Route 4 (Bridges to `TargetMagneticSupport.floor_of_prices` and `small`/`scalar`)** —
  `floor_of_prices_bridge` wraps `TargetMagneticSupport.floor_of_prices`.
  `floor_of_small_and_scalar` derives `FloorGoal P` for any `P : Schedules`
  (including growing ratios, without `coupling` or `twist`) from `size`, `rate`,
  `shift`, `small`, and `scalar` via `three_lines` and IVT;
  `floor_of_partitions_estimates` specializes this to `Energy.Partitions.Estimates`.

* **Route 5 (Exactness / sharpness under `(l, i, N)`-dependent coupling choice)** —
  `floor_of_choice_function`, `floor_of_sup_lower`, `floor_iff_sup_lower`,
  `floor_of_sup_lower_eps`, and `floor_of_size_sup_lower`.
-/

namespace TargetFloor

open MeasureTheory Filter Paper Set TargetReconstruction
open scoped Topology
noncomputable section

open TargetReconstruction.Energy TargetVacuumContinuation TargetMagneticSupport

/-- The exact type of the `floor` field of `TargetReconstruction.Energy.Schedules.Estimates`. -/
abbrev FloorGoal (P : Schedules) : Prop :=
  ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
    Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re

/-! ## Basic schedule and exponential helpers -/

theorem volume_one (P : Schedules) (i : ℕ) : 1 ≤ P.family.V i :=
  one_le_pow₀ ((one_le_div (P.period 0)).2 (P.first i))

theorem k_pos (P : Schedules) : 0 < P.k := by
  rcases Nat.eq_zero_or_pos P.k with hk | hk
  · have h3 := P.third 0
    have hp := P.period 0
    rw [hk, add_zero] at h3
    linarith
  · exact hk

theorem volume_step (P : Schedules) (i : ℕ) : 81 * P.family.V i ≤ P.family.V (i + P.k) := by
  have h : 3 * (P.p i / P.p 0) ≤ P.p (i + P.k) / P.p 0 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (P.third i) (P.period 0).le
  have h0 : 0 ≤ P.p i / P.p 0 := (div_pos (P.period i) (P.period 0)).le
  calc 81 * (P.p i / P.p 0) ^ 4 = (3 * (P.p i / P.p 0)) ^ 4 := by ring
    _ ≤ (P.p (i + P.k) / P.p 0) ^ 4 := pow_le_pow_left₀ (by positivity) h 4

theorem fp_re_eq (P : Schedules) (l i N : ℕ) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) :
    (P.FP l i N y).re =
      Real.exp (-P.u l i N y) * partitionP (P.n l i N) P.c (P.b l i N y).re := by
  rw [P.FP_eq l i N y hy, Complex.ofReal_re]

theorem fp_re_nonneg (P : Schedules) (l i N : ℕ) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) :
    0 ≤ (P.FP l i N y).re := by
  rw [fp_re_eq P l i N hy]
  exact mul_nonneg (Real.exp_pos _).le (partitionP_nonneg (P.n l i N) P.cutoff (P.b l i N y).re)

theorem exp_neg_succ_le_half {V : ℝ} (hV : 1 ≤ V) (A₀ : ℝ) :
    Real.exp (-((A₀ + 1) * V)) ≤ Real.exp (-(A₀ * V)) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have two : (2 : ℝ) ≤ Real.exp V := by
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
      _ ≤ Real.exp V := Real.exp_le_exp.mpr hV
  calc Real.exp (-((A₀ + 1) * V)) * 2
      ≤ Real.exp (-((A₀ + 1) * V)) * Real.exp V :=
        mul_le_mul_of_nonneg_left two (Real.exp_pos _).le
    _ = Real.exp (-(A₀ * V)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ## Route 1: Auxiliary twist comparison (`AuxiliaryTwist.lean`) -/

/-- Uniform-in-`δ` version of the `P`-half of `TargetReconstruction.Energy.TwistCompared`.
Required when the witnessing coupling `y` depends on the cutoff depth `N`. -/
def UniformTwistP (P : Schedules) (aux : AuxNumbers) : Prop :=
  ∀ l i, ∀ ε > 0, ∀ᶠ N in atTop, ∀ y ∈ Icc P.lo P.hi,
    |Real.exp (-P.u l i N y) * partitionP (P.n l i N) P.c (P.b l i N y).re -
      Real.exp (-aux.scalar l i N y) *
        auxiliaryP (P.n l i N) P.c (aux.b l i N y) (aux.heat l i N y) (aux.mass l i N y)| ≤ ε

/-- `UniformTwistP` implies the second (`P`) conjunct of the pointwise `TwistCompared`. -/
theorem twistComparedP_of_uniform (P : Schedules) (aux : AuxNumbers) (hu : UniformTwistP P aux) :
    ∀ l i, ∀ δ ∈ Icc P.lo P.hi,
      Tendsto (fun N =>
        Real.exp (-P.u l i N δ) * partitionP (P.n l i N) P.c (P.b l i N δ).re -
          Real.exp (-aux.scalar l i N δ) *
            auxiliaryP (P.n l i N) P.c (aux.b l i N δ) (aux.heat l i N δ) (aux.mass l i N δ))
        atTop (𝓝 0) := by
  intro l i δ hδ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hu l i (ε / 2) (by linarith)] with N hN
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hN δ hδ) (by linarith)

/-- Exact `TwistCompared` plus a uniform exponential lower bound on the auxiliary
periodic partition function evaluated on a finite set of couplings `S` (depending
on `(l, i)`, independent of `N`) gives `Schedules.Estimates.floor` with constant
`A₀ + 1`. -/
theorem floor_of_twistCompared_and_auxLower_finset (P : Schedules) (aux : AuxNumbers)
    (hT : TwistCompared P aux)
    (haux : ∃ A₀ : ℝ, ∀ l i, ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc P.lo P.hi ∧
      ∀ᶠ N in atTop, ∃ y ∈ S,
        Real.exp (-(A₀ * P.family.V (i * P.k))) ≤
          Real.exp (-aux.scalar l (i * P.k) N y) *
            auxiliaryP (P.n l (i * P.k) N) P.c (aux.b l (i * P.k) N y)
              (aux.heat l (i * P.k) N y) (aux.mass l (i * P.k) N y)) :
    FloorGoal P := by
  obtain ⟨A₀, hA₀⟩ := haux
  refine ⟨A₀ + 1, fun l i => ?_⟩
  obtain ⟨S, hS, hev⟩ := hA₀ l i
  set V : ℝ := P.family.V (i * P.k)
  set ε : ℝ := Real.exp (-(A₀ * V)) / 2
  have hε : 0 < ε := by positivity
  have hall : ∀ᶠ N in atTop, ∀ y ∈ S,
      |Real.exp (-P.u l (i * P.k) N y) * partitionP (P.n l (i * P.k) N) P.c (P.b l (i * P.k) N y).re -
        Real.exp (-aux.scalar l (i * P.k) N y) *
          auxiliaryP (P.n l (i * P.k) N) P.c (aux.b l (i * P.k) N y)
            (aux.heat l (i * P.k) N y) (aux.mass l (i * P.k) N y)| < ε := by
    refine (Filter.eventually_all_finset S).2 fun y hy => ?_
    have hp := (hT l (i * P.k) y (hS hy)).2
    filter_upwards [(Metric.tendsto_nhds.1 hp) ε hε] with N hN
    rwa [Real.dist_eq, sub_zero] at hN
  filter_upwards [hev, hall] with N ⟨y, hyS, hlow⟩ hclose
  have hy : y ∈ Icc P.lo P.hi := hS hyS
  refine ⟨y, hy, ?_⟩
  have hmargin : Real.exp (-((A₀ + 1) * V)) ≤ ε := exp_neg_succ_le_half (volume_one P (i * P.k)) A₀
  have hdiff := (abs_lt.1 (hclose y hyS)).1
  rw [fp_re_eq P l (i * P.k) N hy]
  dsimp only [ε] at hmargin hdiff
  linarith

/-- Exact `TwistCompared` plus a fixed-per-`(l, i)` coupling auxiliary lower bound
gives `Schedules.Estimates.floor` with constant `A₀ + 1`. -/
theorem floor_of_twistCompared_and_auxLower_fixed (P : Schedules) (aux : AuxNumbers)
    (hT : TwistCompared P aux)
    (haux : ∃ A₀ : ℝ, ∀ l i, ∃ y ∈ Icc P.lo P.hi, ∀ᶠ N in atTop,
      Real.exp (-(A₀ * P.family.V (i * P.k))) ≤
        Real.exp (-aux.scalar l (i * P.k) N y) *
          auxiliaryP (P.n l (i * P.k) N) P.c (aux.b l (i * P.k) N y)
            (aux.heat l (i * P.k) N y) (aux.mass l (i * P.k) N y)) :
    FloorGoal P := by
  obtain ⟨A₀, hA₀⟩ := haux
  refine floor_of_twistCompared_and_auxLower_finset P aux hT ⟨A₀, fun l i => ?_⟩
  obtain ⟨y, hy, hev⟩ := hA₀ l i
  refine ⟨{y}, by simpa using hy, hev.mono fun N hN => ⟨y, Finset.mem_singleton_self y, hN⟩⟩

/-- Uniform-in-`y` twist comparison (`UniformTwistP`) plus a moving-`y(l, i, N)`
exponential lower bound on the auxiliary periodic partition function gives
`Schedules.Estimates.floor` with constant `A₀ + 1`. -/
theorem floor_of_uniformTwist_and_auxLower (P : Schedules) (aux : AuxNumbers)
    (hU : UniformTwistP P aux)
    (haux : ∃ A₀ : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      Real.exp (-(A₀ * P.family.V (i * P.k))) ≤
        Real.exp (-aux.scalar l (i * P.k) N y) *
          auxiliaryP (P.n l (i * P.k) N) P.c (aux.b l (i * P.k) N y)
            (aux.heat l (i * P.k) N y) (aux.mass l (i * P.k) N y)) :
    FloorGoal P := by
  obtain ⟨A₀, hA₀⟩ := haux
  refine ⟨A₀ + 1, fun l i => ?_⟩
  set V : ℝ := P.family.V (i * P.k)
  set ε : ℝ := Real.exp (-(A₀ * V)) / 2
  have hε : 0 < ε := by positivity
  filter_upwards [hA₀ l i, hU l (i * P.k) ε hε] with N ⟨y, hy, hlow⟩ hclose
  refine ⟨y, hy, ?_⟩
  have hmargin : Real.exp (-((A₀ + 1) * V)) ≤ ε := exp_neg_succ_le_half (volume_one P (i * P.k)) A₀
  have hdiff := (abs_le.1 (hclose y hy)).1
  rw [fp_re_eq P l (i * P.k) N hy]
  dsimp only [ε] at hmargin hdiff
  linarith

/-! ## Route 2: Cumulant / free-energy lower bound + `TargetMagneticSupport.strict` -/

/-- Exact log equivalence at every `(l, i, N, y)` using `TargetMagneticSupport.strict`
so that `partitionP > 0` and `Real.log` is strictly well-defined and finite. -/
theorem fp_ge_exp_iff_log_ge (P : Schedules) (l i N : ℕ) {y : ℝ} (hy : y ∈ Icc P.lo P.hi)
    (t : ℝ) :
    Real.exp t ≤ (P.FP l i N y).re ↔
      t ≤ Real.log (partitionP (P.n l i N) P.c (P.b l i N y).re) - P.u l i N y := by
  have hfp : 0 < (P.FP l i N y).re := fp P l i N hy
  have hpos : 0 < partitionP (P.n l i N) P.c (P.b l i N y).re :=
    strict (P.n l i N) P.cutoff (P.b l i N y).re
  rw [← Real.le_log_iff_exp_le hfp, fp_re_eq P l i N hy,
    Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  constructor <;> intro h <;> linarith

/-- The ratio `twistedIntegral N β c / massIntegral N` is purely real and equals
`(partitionP N c β : ℂ)`. -/
theorem twistedIntegral_div_massIntegral_eq (N : ℕ+) {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ) :
    twistedIntegral N β c / massIntegral N = (partitionP N c β : ℂ) := by
  have h := original true N hc β
  rw [flux N hc β] at h
  simp only [if_true] at h
  rw [h, mul_div_cancel_right₀ _ mass_ne]

/-- Uniform-in-`N` lower bound on the compensated free energy
`log (partitionP ...) - u` gives `Schedules.Estimates.floor` with the same constant. -/
theorem floor_of_cumulant_freeEnergy (P : Schedules)
    (h : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      -(A * P.family.V (i * P.k)) ≤
        Real.log (partitionP (P.n l (i * P.k) N) P.c (P.b l (i * P.k) N y).re) -
          P.u l (i * P.k) N y) :
    FloorGoal P := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun l i => (hA l i).mono fun N ⟨y, hy, hlog⟩ =>
    ⟨y, hy, (fp_ge_exp_iff_log_ge P l (i * P.k) N hy _).2 hlog⟩⟩

/-- Exact equivalence between `Schedules.Estimates.floor` and the uniform-in-`N`
compensated free-energy lower bound, certified finite everywhere by
`TargetMagneticSupport.strict`. -/
theorem floor_of_cumulant_freeEnergy_iff (P : Schedules) :
    FloorGoal P ↔
      ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
        -(A * P.family.V (i * P.k)) ≤
          Real.log (partitionP (P.n l (i * P.k) N) P.c (P.b l (i * P.k) N y).re) -
            P.u l (i * P.k) N y := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun l i => (hA l i).mono fun N ⟨y, hy, hfp⟩ =>
      ⟨y, hy, (fp_ge_exp_iff_log_ge P l (i * P.k) N hy _).1 hfp⟩⟩
  · exact floor_of_cumulant_freeEnergy P

/-- Equivalent form written explicitly with `(twistedIntegral / massIntegral).re`. -/
theorem floor_of_raw_freeEnergy (P : Schedules)
    (h : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      -(A * P.family.V (i * P.k)) ≤
        Real.log ((twistedIntegral (P.n l (i * P.k) N) (P.b l (i * P.k) N y).re P.c /
          massIntegral (P.n l (i * P.k) N)).re) - P.u l (i * P.k) N y) :
    FloorGoal P :=
  floor_of_cumulant_freeEnergy P h

/-- Direct bridge from the `β = 0` magnetic anchor (`TargetMagneticSupport.anchor`):
lower-bounding `log (partitionP N c 0) + β * middle (N*2) - |β| * width (N*2) - u`
uniformly in `N` yields `Schedules.Estimates.floor`. -/
theorem floor_of_origin_freeEnergy (P : Schedules)
    (h : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      -(A * P.family.V (i * P.k)) ≤
        Real.log (partitionP (P.n l (i * P.k) N) P.c 0) +
          (P.b l (i * P.k) N y).re * middle (P.n l (i * P.k) N * 2) -
          |(P.b l (i * P.k) N y).re| * width (P.n l (i * P.k) N * 2) -
          P.u l (i * P.k) N y) :
    FloorGoal P := by
  obtain ⟨A, hA⟩ := h
  refine floor_of_cumulant_freeEnergy P ⟨A, fun l i => (hA l i).mono fun N ⟨y, hy, hlog⟩ => ?_⟩
  refine ⟨y, hy, ?_⟩
  set n := P.n l (i * P.k) N
  set β := (P.b l (i * P.k) N y).re
  have hanc := anchor n P.cutoff β
  have h0 : 0 < partitionP n P.c 0 := origin n P.cutoff
  have hβ : 0 < partitionP n P.c β := strict n P.cutoff β
  have hlg := Real.log_le_log (mul_pos (Real.exp_pos _) h0) hanc
  rw [Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp] at hlg
  linarith

/-! ## Route 3: Uniform Haar neighborhood volume lower bound (`#2879` + `Twisted.Nonneg`) -/

/-- Exact real Haar-integral representation of `partitionP` matching `Paper.Target`
and `TargetVacuumContinuation`. -/
theorem partitionP_eq_integral_amplitude (N : ℕ+) {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ) :
    partitionP N c β =
      ∫ U : GaugeField (N * 2), Real.exp (β * action true U) * amplitude true c U
        ∂gaugeMeasure (N * 2) := by
  have h := flux N hc β
  rw [Z, tilt_real, Complex.ofReal_inj] at h
  exact h.symm

/-- Any real function `r` witnessing the pointwise `Twisted.Nonneg` factorization
into `massIntegral N` agrees pointwise with the canonical `Paper.Target` integrand
`fun U => Real.exp (β * action true U) * amplitude true c U`. -/
theorem partitionP_integrand_eq_of_factor (N : ℕ+) {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {r : GaugeField (N * 2) → ℝ}
    (hr_eq : ∀ U : GaugeField (N * 2),
      (twistedWeight β c U : ℂ) *
        berezin (gaussian (onSpin chargeConj * periodicOverlap (fermionLinks U))) =
      (r U : ℂ) * massIntegral N) :
    ∀ U : GaugeField (N * 2), r U = Real.exp (β * action true U) * amplitude true c U := by
  intro U
  have hf := full_value true hc β U
  simp only [if_true, atom] at hf
  have hcast : (r U : ℂ) = ((Real.exp (β * action true U) * amplitude true c U : ℝ) : ℂ) :=
    mul_right_cancel₀ mass_ne ((hr_eq U).symm.trans hf)
  exact Complex.ofReal_injective hcast

/-- Fixed-`N` quantitative Haar lower bound on `partitionP N c β` from a measurable
set `S ⊆ GaugeField (N * 2)` of measure at least `ENNReal.ofReal (exp (-a))` on which
the real nonnegative integrand is at least `exp (-b)`. -/
theorem partitionP_ge_of_haar_set (N : ℕ+) {c : SU2 → ℝ} (hc : IsCutoff c) (β a b : ℝ)
    {S : Set (GaugeField (N * 2))} (hSm : MeasurableSet S)
    (hvol : ENNReal.ofReal (Real.exp (-a)) ≤ gaugeMeasure (N * 2) S)
    (hpt : ∀ U ∈ S, Real.exp (-b) ≤ Real.exp (β * action true U) * amplitude true c U) :
    Real.exp (-(a + b)) ≤ partitionP N c β := by
  set μ := gaugeMeasure (N * 2)
  set f : GaugeField (N * 2) → ℝ := fun U => Real.exp (β * action true U) * amplitude true c U
  have hfi : Integrable f μ :=
    TargetMagneticSupport.integrable (action_cont true).measurable (action_le true)
      (amplitude_integrable N true hc) (amplitude_nonneg true hc) β
  have hf0 : ∀ U, 0 ≤ f U := fun U => mul_nonneg (Real.exp_pos _).le (amplitude_nonneg true hc U)
  have hμS : Real.exp (-a) ≤ (μ S).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top μ S) hvol
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hconst : ∫ _ in S, Real.exp (-b) ∂μ = (μ S).toReal * Real.exp (-b) := by
    simp [integral_const, Measure.real, smul_eq_mul]
  have hmono : ∫ _ in S, Real.exp (-b) ∂μ ≤ ∫ U in S, f U ∂μ :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ S)) hfi.integrableOn hSm hpt
  have hle_full : ∫ U in S, f U ∂μ ≤ ∫ U, f U ∂μ :=
    setIntegral_le_integral hfi (ae_of_all _ hf0)
  rw [partitionP_eq_integral_amplitude N hc β]
  calc Real.exp (-(a + b))
      = Real.exp (-a) * Real.exp (-b) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ (μ S).toReal * Real.exp (-b) := mul_le_mul_of_nonneg_right hμS (Real.exp_pos _).le
    _ = ∫ _ in S, Real.exp (-b) ∂μ := hconst.symm
    _ ≤ ∫ U in S, f U ∂μ := hmono
    _ ≤ ∫ U, f U ∂μ := hle_full

/-- `Twisted.Nonneg` variant of `partitionP_ge_of_haar_set`: any pointwise real factor
`r` into `massIntegral N` works without a separate integrability hypothesis. -/
theorem partitionP_ge_of_nonneg_factor (N : ℕ+) {c : SU2 → ℝ} (hc : IsCutoff c) (β a b : ℝ)
    {r : GaugeField (N * 2) → ℝ}
    (hr_eq : ∀ U : GaugeField (N * 2),
      (twistedWeight β c U : ℂ) *
        berezin (gaussian (onSpin chargeConj * periodicOverlap (fermionLinks U))) =
      (r U : ℂ) * massIntegral N)
    {S : Set (GaugeField (N * 2))} (hSm : MeasurableSet S)
    (hvol : ENNReal.ofReal (Real.exp (-a)) ≤ gaugeMeasure (N * 2) S)
    (hpt : ∀ U ∈ S, Real.exp (-b) ≤ r U) :
    Real.exp (-(a + b)) ≤ partitionP N c β := by
  have heq := partitionP_integrand_eq_of_factor N hc β hr_eq
  exact partitionP_ge_of_haar_set N hc β a b hSm hvol (fun U hU => (hpt U hU).trans_eq (heq U))

/-- Uniform-in-`N` Haar neighborhood volume lower bound gives
`Schedules.Estimates.floor` with constant `c₁ + c₂ + c₃`. -/
theorem floor_of_haar_neighborhood (P : Schedules) (c₁ c₂ c₃ : ℝ)
    (h : ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      ∃ S : Set (GaugeField (P.n l (i * P.k) N * 2)),
        MeasurableSet S ∧
        ENNReal.ofReal (Real.exp (-(c₁ * P.family.V (i * P.k)))) ≤
          gaugeMeasure (P.n l (i * P.k) N * 2) S ∧
        (∀ U ∈ S, Real.exp (-(c₂ * P.family.V (i * P.k))) ≤
          Real.exp ((P.b l (i * P.k) N y).re * action true U) * amplitude true P.c U) ∧
        P.u l (i * P.k) N y ≤ c₃ * P.family.V (i * P.k)) :
    FloorGoal P := by
  refine ⟨c₁ + c₂ + c₃, fun l i => (h l i).mono fun N ⟨y, hy, S, hSm, hvol, hpt, hu⟩ => ?_⟩
  refine ⟨y, hy, ?_⟩
  set V := P.family.V (i * P.k)
  have hP := partitionP_ge_of_haar_set (P.n l (i * P.k) N) P.cutoff
    (P.b l (i * P.k) N y).re (c₁ * V) (c₂ * V) hSm hvol hpt
  rw [fp_re_eq P l (i * P.k) N hy]
  calc Real.exp (-((c₁ + c₂ + c₃) * V))
      = Real.exp (-(c₃ * V)) * Real.exp (-(c₁ * V + c₂ * V)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-P.u l (i * P.k) N y) *
          partitionP (P.n l (i * P.k) N) P.c (P.b l (i * P.k) N y).re :=
        mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hu)) hP (Real.exp_pos _).le (Real.exp_pos _).le

/-- `Twisted.Nonneg` factorization form of `floor_of_haar_neighborhood`. -/
theorem floor_of_haar_neighborhood_of_factor (P : Schedules) (c₁ c₂ c₃ : ℝ)
    (h : ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      ∃ r : GaugeField (P.n l (i * P.k) N * 2) → ℝ,
        (∀ U : GaugeField (P.n l (i * P.k) N * 2),
          (twistedWeight (P.b l (i * P.k) N y).re P.c U : ℂ) *
            berezin (gaussian (onSpin chargeConj * periodicOverlap (fermionLinks U))) =
          (r U : ℂ) * massIntegral (P.n l (i * P.k) N)) ∧
        ∃ S : Set (GaugeField (P.n l (i * P.k) N * 2)),
          MeasurableSet S ∧
          ENNReal.ofReal (Real.exp (-(c₁ * P.family.V (i * P.k)))) ≤
            gaugeMeasure (P.n l (i * P.k) N * 2) S ∧
          (∀ U ∈ S, Real.exp (-(c₂ * P.family.V (i * P.k))) ≤ r U) ∧
          P.u l (i * P.k) N y ≤ c₃ * P.family.V (i * P.k)) :
    FloorGoal P := by
  refine floor_of_haar_neighborhood P c₁ c₂ c₃ fun l i => (h l i).mono ?_
  rintro N ⟨y, hy, r, hr_eq, S, hSm, hvol, hpt, hu⟩
  have heq := partitionP_integrand_eq_of_factor (P.n l (i * P.k) N) P.cutoff
    (P.b l (i * P.k) N y).re hr_eq
  exact ⟨y, hy, S, hSm, hvol, fun U hU => (hpt U hU).trans_eq (heq U), hu⟩

/-- Split form of `floor_of_haar_neighborhood` separating the action, cutoff product
`fixed true P.c`, and fermion determinant/Pfaffian ratio `ratio true (fermionLinks U)`. -/
theorem floor_of_haar_neighborhood_parts (P : Schedules) (c₁ b₁ b₂ b₃ c₃ : ℝ)
    (h : ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      ∃ S : Set (GaugeField (P.n l (i * P.k) N * 2)),
        MeasurableSet S ∧
        ENNReal.ofReal (Real.exp (-(c₁ * P.family.V (i * P.k)))) ≤
          gaugeMeasure (P.n l (i * P.k) N * 2) S ∧
        (∀ U ∈ S,
          -(b₁ * P.family.V (i * P.k)) ≤ (P.b l (i * P.k) N y).re * action true U ∧
          Real.exp (-(b₂ * P.family.V (i * P.k))) ≤ fixed true P.c U ∧
          Real.exp (-(b₃ * P.family.V (i * P.k))) ≤ ratio true (fermionLinks U)) ∧
        P.u l (i * P.k) N y ≤ c₃ * P.family.V (i * P.k)) :
    FloorGoal P := by
  refine floor_of_haar_neighborhood P c₁ (b₁ + b₂ + b₃) c₃ fun l i => (h l i).mono ?_
  rintro N ⟨y, hy, S, hSm, hvol, hpt, hu⟩
  refine ⟨y, hy, S, hSm, hvol, fun U hU => ?_, hu⟩
  obtain ⟨hact, hfix, hrat⟩ := hpt U hU
  unfold amplitude
  rw [show Real.exp (-((b₁ + b₂ + b₃) * P.family.V (i * P.k))) =
      Real.exp (-(b₁ * P.family.V (i * P.k))) *
        (Real.exp (-(b₂ * P.family.V (i * P.k))) * Real.exp (-(b₃ * P.family.V (i * P.k)))) by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  exact mul_le_mul (Real.exp_le_exp.mpr hact)
    (mul_le_mul hfix hrat (Real.exp_pos _).le (fixed_nonneg true P.cutoff U))
    (by positivity) (Real.exp_pos _).le

/-- Cardinality of the fine-lattice link set `Lattice (N * 2) × Fin 4`: `4 * (2N)^4`. -/
theorem fine_link_card (N : ℕ+) :
    Fintype.card (Paper.Lattice (N * 2) × Fin 4) = 4 * ((N * 2 : ℕ+) : ℕ) ^ 4 := by
  change Fintype.card ((Fin 4 → ZMod ((N * 2 : ℕ+) : ℕ)) × Fin 4) = _
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- Product Haar measure lower bound on a measurable cylinder `Set.univ.pi T`,
exposing the exact fine-lattice link count `4 * (2N)^4`. -/
theorem haar_cylinder_ge (N : ℕ+) (T : Paper.Lattice (N * 2) × Fin 4 → Set SU2) (α : ℝ)
    (hTm : ∀ e, ENNReal.ofReal (Real.exp (-α)) ≤ haar (T e)) :
    ENNReal.ofReal (Real.exp (-(α * (4 * ((N * 2 : ℕ+) : ℕ) ^ 4 : ℝ)))) ≤
      gaugeMeasure (N * 2) (Set.univ.pi T) := by
  have hpi : gaugeMeasure (N * 2) (Set.univ.pi T) =
      ∏ e : Paper.Lattice (N * 2) × Fin 4, haar (T e) := by
    unfold gaugeMeasure
    exact Measure.pi_pi (fun _ => haar) T
  rw [hpi]
  have hprod : ∏ _e : Paper.Lattice (N * 2) × Fin 4, ENNReal.ofReal (Real.exp (-α)) ≤
      ∏ e : Paper.Lattice (N * 2) × Fin 4, haar (T e) :=
    Finset.prod_le_prod' fun e _ => hTm e
  refine le_trans (le_of_eq ?_) hprod
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [Finset.sum_const, Finset.card_univ, fine_link_card N, nsmul_eq_mul]
  push_cast
  ring

/-- Product-cylinder corollary of `floor_of_haar_neighborhood`. Explicitly retains the
open fine-lattice-vs-physical-volume scaling hypothesis `α * 4 * (2N)^4 ≤ c₁ * V`. -/
theorem floor_of_haar_cylinder (P : Schedules) (c₁ c₂ c₃ : ℝ)
    (h : ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
      ∃ (T : Paper.Lattice (P.n l (i * P.k) N * 2) × Fin 4 → Set SU2) (α : ℝ),
        (∀ e, MeasurableSet (T e)) ∧
        (∀ e, ENNReal.ofReal (Real.exp (-α)) ≤ haar (T e)) ∧
        α * (4 * ((P.n l (i * P.k) N * 2 : ℕ+) : ℕ) ^ 4 : ℝ) ≤ c₁ * P.family.V (i * P.k) ∧
        (∀ U ∈ Set.univ.pi T, Real.exp (-(c₂ * P.family.V (i * P.k))) ≤
          Real.exp ((P.b l (i * P.k) N y).re * action true U) * amplitude true P.c U) ∧
        P.u l (i * P.k) N y ≤ c₃ * P.family.V (i * P.k)) :
    FloorGoal P := by
  refine floor_of_haar_neighborhood P c₁ c₂ c₃ fun l i => (h l i).mono ?_
  rintro N ⟨y, hy, T, α, hTm, hhaar, hscale, hpt, hu⟩
  refine ⟨y, hy, Set.univ.pi T, MeasurableSet.univ_pi hTm, ?_, hpt, hu⟩
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hscale))) ?_
  exact haar_cylinder_ge (P.n l (i * P.k) N) T α hhaar

/-! ## Route 4: Bridges to `TargetMagneticSupport.floor_of_prices` and `small`/`scalar` -/

/-- Direct bridge to `TargetMagneticSupport.floor_of_prices`. -/
theorem floor_of_prices_bridge (P : Schedules) (a b d : ℝ)
    (h : ∀ l i, ∀ᶠ j in atTop, ∃ y ∈ Icc P.lo P.hi, ∃ x : ℝ,
      Real.exp (-(a * P.family.V (i * P.k))) ≤ (P.F l (i * P.k) j y).re ∧
      cost (P.n l (i * P.k) j) P.c x ≤ b * P.family.V (i * P.k) ∧
      |(P.b l (i * P.k) j y).re - x| * (2 * width (P.n l (i * P.k) j * 2)) ≤
        d * P.family.V (i * P.k)) :
    FloorGoal P :=
  TargetMagneticSupport.floor_of_prices P a b d h

/-- Reachability along a step `(l, i + k, N) → (l + 1, i, N + K)` using only the real
`rate` and `shift` clauses (no holomorphic `coupling` hypothesis needed). -/
private theorem reach_real (P : Schedules) (hC₁ : 0 < P.C₁) (hspace : P.lo + 4 * P.C₁ ≤ P.hi)
    {c D : ℝ} (hc : 0 < c)
    (hrate : ∀ l i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y →
      c * (y - x) ≤ (P.b l i N y).re - (P.b l i N x).re ∧
        (P.b l i N y).re - (P.b l i N x).re ≤ D * (y - x))
    (hshift : ∀ l i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi,
      ∃ δ' ∈ Icc (δ - P.C₁) δ, (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re)
    (l i N : ℕ) {δ' : ℝ} (hδ' : δ' ∈ Icc (P.lo + P.C₁) (P.hi - P.C₁)) :
    ∃ δ ∈ Icc δ' (δ' + P.C₁), (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re := by
  have sub : Icc δ' (δ' + P.C₁) ⊆ Icc P.lo P.hi :=
    fun y hy => ⟨by linarith [hδ'.1, hy.1], by linarith [hδ'.2, hy.2]⟩
  have mono : ∀ l i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y →
      (P.b l i N x).re ≤ (P.b l i N y).re := fun l i N x hx y hy hxy => by
    have := (hrate l i N x hx y hy hxy).1
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 hxy)]
  have hD : 0 ≤ D := by
    have hlo : P.lo ∈ Icc P.lo P.hi := ⟨le_rfl, by linarith⟩
    have hhi : P.hi ∈ Icc P.lo P.hi := ⟨by linarith, le_rfl⟩
    have := hrate 0 0 0 P.lo hlo P.hi hhi (by linarith)
    nlinarith
  have hlip : LipschitzOnWith (Real.toNNReal D)
      (fun δ : ℝ => (P.b l (i + P.k) N δ).re) (Icc δ' (δ' + P.C₁)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal D hD, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · have ⟨h1, h2⟩ := hrate l (i + P.k) N x (sub hx) y (sub hy) hxy
      have hnn : 0 ≤ (P.b l (i + P.k) N y).re - (P.b l (i + P.k) N x).re := by
        nlinarith [mul_nonneg hc.le (sub_nonneg.2 hxy)]
      rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h2
    · have ⟨h1, h2⟩ := hrate l (i + P.k) N y (sub hy) x (sub hx) hyx
      have hnn : 0 ≤ (P.b l (i + P.k) N x).re - (P.b l (i + P.k) N y).re := by
        nlinarith [mul_nonneg hc.le (sub_nonneg.2 hyx)]
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.2 hyx)]
      exact h2
  have mem : δ' ∈ Icc P.lo P.hi := sub ⟨le_rfl, by linarith⟩
  obtain ⟨a, ha, ea⟩ := hshift l i N δ' ⟨hδ'.1, mem.2⟩
  obtain ⟨b, hb, eb⟩ := hshift l i N (δ' + P.C₁) ⟨by linarith [hδ'.1], by linarith [hδ'.2]⟩
  have low : (P.b l (i + P.k) N δ').re ≤ (P.b (l + 1) i (N + P.K) δ').re :=
    ea ▸ mono (l + 1) i (N + P.K) a ⟨by linarith [ha.1, hδ'.1], ha.2.trans mem.2⟩ δ' mem ha.2
  have high : (P.b (l + 1) i (N + P.K) δ').re ≤ (P.b l (i + P.k) N ((δ' + P.C₁ : ℝ) : ℂ)).re := by
    rw [eb]
    exact mono (l + 1) i (N + P.K) δ' mem b ⟨by linarith [hb.1, hδ'.1], by linarith [hb.2, hδ'.2]⟩
      (by linarith [hb.1])
  exact intermediate_value_Icc (by linarith : δ' ≤ δ' + P.C₁) hlip.continuousOn ⟨low, high⟩

/-- Family generalization of the `small` + `scalar` ⇒ `floor` induction (without
requiring `coupling` or `twist`): works for any `P : Schedules`, including growing
ratios. Every unproved estimate remains an explicit hypothesis. -/
theorem floor_of_small_and_scalar (P : Schedules)
    (hlo : 0 ≤ P.lo) (hhi : P.hi ≤ P.R / 8)
    (hC₁ : 0 < P.C₁) (hspace : P.lo + 4 * P.C₁ ≤ P.hi)
    (hsize : ∃ M : ℝ, ∀ l i N,
      DifferentiableOn ℂ (P.FP l i N) (Metric.ball 0 P.R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖P.FP l i N z‖ ≤ Real.exp (M * P.family.V i))
    (hsmall : ∃ A₀ : ℝ, ∀ l, ∀ i < P.k, ∀ N, ∀ δ ∈ Icc P.lo P.hi,
      Real.exp (-A₀) ≤ (P.FP l i N δ).re)
    (hrate : ∃ c > 0, ∃ D : ℝ, ∀ l i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y →
      c * (y - x) ≤ (P.b l i N y).re - (P.b l i N x).re ∧
        (P.b l i N y).re - (P.b l i N x).re ≤ D * (y - x))
    (hshift : ∀ l i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi,
      ∃ δ' ∈ Icc (δ - P.C₁) δ, (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re)
    (hscalar : ∃ η : ℝ, ∀ l i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∀ δ' ∈ Icc (δ - P.C₁) δ,
      (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re →
      P.u l (i + P.k) N δ - P.u (l + 1) i (N + P.K) δ' ≤ η * P.family.V (i + P.k)) :
    FloorGoal P := by
  obtain ⟨M₀, hM₀⟩ := hsize
  obtain ⟨A₀, hA₀⟩ := hsmall
  obtain ⟨c, hc, D, hr⟩ := hrate
  obtain ⟨η₀, hη₀⟩ := hscalar
  set m : ℝ := (P.lo + P.hi) / 2
  set r : ℝ := (P.hi - P.lo) / 2 - P.C₁
  set M : ℝ := max M₀ 0
  set η : ℝ := max η₀ 0
  set A : ℝ := max A₀ (4 * (M + η) + 1)
  have hM : M₀ ≤ M := le_max_left _ _
  have M0 : 0 ≤ M := le_max_right _ _
  have hη : η₀ ≤ η := le_max_left _ _
  have η0 : 0 ≤ η := le_max_right _ _
  have hAA₀ : A₀ ≤ A := le_max_left _ _
  have hA1 : 4 * (M + η) + 1 ≤ A := le_max_right _ _
  have hmid : m ∈ Icc P.lo P.hi := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have norm_fp : ∀ l i N, ∀ {δ : ℝ}, δ ∈ Icc P.lo P.hi → ‖P.FP l i N δ‖ = (P.FP l i N δ).re := by
    intro l i N δ hδ
    rw [P.FP_eq l i N δ hδ, Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (partitionP_nonneg _ P.cutoff _))]
  suffices H : ∀ i l N, ∃ y : ℝ, |y - m| ≤ r ∧
      Real.exp (-(A * P.family.V i)) ≤ (P.FP l i N y).re by
    refine ⟨A, fun l i => .of_forall fun N => ?_⟩
    obtain ⟨y, hy, e⟩ := H (i * P.k) l N
    obtain ⟨b1, b2⟩ := abs_le.1 hy
    exact ⟨y, ⟨by dsimp [m, r] at b1; linarith, by dsimp [m, r] at b2; linarith⟩, e⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro l N
  rcases lt_or_ge i P.k with hi | hi
  · refine ⟨m, by rw [sub_self, abs_zero]; dsimp [r]; linarith, ?_⟩
    have hv : 1 ≤ P.family.V i := volume_one P i
    refine (Real.exp_le_exp.2 ?_).trans (hA₀ l i hi N m hmid)
    nlinarith
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨δ', hδ', e'⟩ := ih i' (by have := k_pos P; omega) (l + 1) (N + P.K)
    obtain ⟨b1, b2⟩ := abs_le.1 hδ'
    obtain ⟨δ, hδ, eβ⟩ := reach_real P hC₁ hspace hc hr hshift l i' N
      (δ' := δ') ⟨by dsimp [m, r] at b1; linarith, by dsimp [m, r] at b2; linarith⟩
    have m1 : δ ∈ Icc P.lo P.hi :=
      ⟨by dsimp [m, r] at b1; linarith [hδ.1], by dsimp [m, r] at b2; linarith [hδ.2]⟩
    have m2 : δ' ∈ Icc P.lo P.hi :=
      ⟨by dsimp [m, r] at b1; linarith, by dsimp [m, r] at b2; linarith⟩
    have hδs : δ ∈ Icc (P.lo + P.C₁) P.hi :=
      ⟨by dsimp [m, r] at b1; linarith [hδ.1], m1.2⟩
    have hδ's : δ' ∈ Icc (δ - P.C₁) δ := ⟨by linarith [hδ.2], hδ.1⟩
    have hscalar_step := hη₀ l i' N δ hδs δ' hδ's eβ
    have hsc : P.u l (i' + P.k) N δ - P.u (l + 1) i' (N + P.K) δ' ≤
        η * P.family.V (i' + P.k) :=
      hscalar_step.trans (by
        have := volume_one P (i' + P.k)
        nlinarith)
    have hcomp : (P.FP (l + 1) i' (N + P.K) δ').re ≤
        Real.exp (η * P.family.V (i' + P.k)) * (P.FP l (i' + P.k) N δ).re := by
      rw [fp_re_eq P (l + 1) i' (N + P.K) m2, fp_re_eq P l (i' + P.k) N m1, ← P.same l i' N, ← eβ]
      have hnn : 0 ≤ partitionP (P.n l (i' + P.k) N) P.c (P.b l (i' + P.k) N δ).re :=
        partitionP_nonneg _ P.cutoff _
      calc Real.exp (-P.u (l + 1) i' (N + P.K) δ') *
              partitionP (P.n l (i' + P.k) N) P.c (P.b l (i' + P.k) N δ).re
          = Real.exp (P.u l (i' + P.k) N δ - P.u (l + 1) i' (N + P.K) δ') *
              (Real.exp (-P.u l (i' + P.k) N δ) *
                partitionP (P.n l (i' + P.k) N) P.c (P.b l (i' + P.k) N δ).re) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (η * P.family.V (i' + P.k)) *
              (Real.exp (-P.u l (i' + P.k) N δ) *
                partitionP (P.n l (i' + P.k) N) P.c (P.b l (i' + P.k) N δ).re) := by
              gcongr
    set W := P.family.V (i' + P.k)
    have W1 : 1 ≤ W := volume_one P (i' + P.k)
    have W2 : 81 * P.family.V i' ≤ W := volume_step P i'
    have low : Real.exp (-(η * W + A * P.family.V i')) ≤ ‖P.FP l (i' + P.k) N δ‖ := by
      rw [norm_fp l (i' + P.k) N m1]
      have s' : Real.exp (-(A * P.family.V i')) ≤
          Real.exp (η * W) * (P.FP l (i' + P.k) N δ).re := e'.trans hcomp
      calc Real.exp (-(η * W + A * P.family.V i'))
          = Real.exp (-(η * W)) * Real.exp (-(A * P.family.V i')) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(η * W)) * (Real.exp (η * W) * (P.FP l (i' + P.k) N δ).re) := by gcongr
        _ = (P.FP l (i' + P.k) N δ).re := by rw [← mul_assoc, ← Real.exp_add]; simp
    by_contra hcon
    have con : ∀ y : ℝ, |y - m| ≤ r → ‖P.FP l (i' + P.k) N y‖ < Real.exp (-(A * W)) := by
      intro y hy
      obtain ⟨y1, y2⟩ := abs_le.1 hy
      rw [norm_fp l (i' + P.k) N ⟨by dsimp [m, r] at y1; linarith, by dsimp [m, r] at y2; linarith⟩]
      exact not_le.1 fun hf => hcon ⟨y, hy, hf⟩
    have up := TargetReconstruction.Energy.Slope.three_lines
      (D := P.FP l (i' + P.k) N) (R := P.R) (m := m) (r := r)
      (b := Real.exp (-(A * W))) (B := Real.exp (M * W))
      (hM₀ l (i' + P.k) N).1
      (by dsimp [r]; linarith)
      (by dsimp [m]; linarith)
      (by dsimp [m, r]; linarith)
      (by dsimp [r]; linarith)
      (Real.exp_pos _).le
      (Real.exp_le_exp.2 (by nlinarith))
      (fun z hz => ((hM₀ l (i' + P.k) N).2 z hz).trans (Real.exp_le_exp.2 (by nlinarith)))
      (fun y hy => (con y hy).le)
      (x := δ)
      (abs_le.2 ⟨by dsimp [m, r] at b1 b2 ⊢; linarith [hδ.1], by dsimp [m, r] at b1 b2 ⊢; linarith [hδ.2]⟩)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at up
    have hlog := Real.exp_le_exp.1 (low.trans up)
    have hVi : 1 ≤ P.family.V i' := volume_one P i'
    nlinarith

/-- Bridge from the single-schedule `TargetReconstruction.Energy.Partitions.Estimates`
(with old `small` + `scalar` + `coupling` clauses) directly to `FloorGoal P.schedules`. -/
theorem floor_of_partitions_estimates (P : Partitions) (E : P.Estimates) :
    FloorGoal P.schedules := by
  have inBall : ∀ {x : ℝ}, x ∈ Icc P.lo P.hi → (x : ℂ) ∈ Metric.ball (0 : ℂ) P.R := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (E.lo.trans hx.1)]
    linarith [hx.2, E.hi, E.R]
  refine floor_of_small_and_scalar P.schedules E.lo E.hi E.C₁ E.space ?_ ?_ ?_ ?_ ?_
  · obtain ⟨M, hM⟩ := E.size
    exact ⟨M, fun _ i N => ⟨(hM i N).2.1, fun z hz => ((hM i N).2.2 z hz).2⟩⟩
  · obtain ⟨A₀, hA₀⟩ := E.small
    exact ⟨A₀, fun _ => hA₀⟩
  · obtain ⟨c, hc, hlow⟩ := E.rate
    obtain ⟨D, hD⟩ := E.coupling
    refine ⟨c, hc, D, fun _ i N x hx y hy hxy => ⟨hlow i N x hx y hy hxy, ?_⟩⟩
    have key := (convex_ball (0 : ℂ) P.R).norm_image_sub_le_of_norm_deriv_le
      (f := P.b i N) (C := D)
      (fun z hz => (hD i N).1.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      (hD i N).2 (inBall hx) (inBall hy)
    have he : ‖(y : ℂ) - x‖ = y - x := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hxy)]
    rw [he] at key
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans key
  · intro _ i N δ hδ
    exact E.shift i N δ hδ
  · obtain ⟨η, hη⟩ := E.scalar
    exact ⟨η, fun _ i N δ hδ δ' hδ' e => hη i N δ hδ δ' hδ' e⟩

/-! ## Route 5: Exactness / sharpness under `(l, i, N)`-dependent coupling choice -/

/-- `floor` accepts any choice function `y : ℕ → ℕ → ℕ → ℝ` depending freely on `(l, i, N)`. -/
theorem floor_of_choice_function (P : Schedules) (A : ℝ) (y : ℕ → ℕ → ℕ → ℝ)
    (hmem : ∀ l i, ∀ᶠ N in atTop, y l i N ∈ Icc P.lo P.hi)
    (hlow : ∀ l i, ∀ᶠ N in atTop,
      Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N (y l i N)).re) :
    FloorGoal P :=
  ⟨A, fun l i => (hmem l i).and (hlow l i) |>.mono fun N ⟨hm, hl⟩ => ⟨y l i N, hm, hl⟩⟩

/-- Sharpness via compactness: when `y ↦ (P.FP l (i * P.k) N y).re` is continuous on
`Icc P.lo P.hi` (and `P.lo ≤ P.hi`), a lower bound on the supremum achieves the exact
same constant `A` at a maximizer `y₀ ∈ Icc P.lo P.hi` depending on `(l, i, N)`. -/
theorem floor_of_sup_lower (P : Schedules) (hlh : P.lo ≤ P.hi)
    (hcont : ∀ l i, ∀ᶠ N in atTop,
      ContinuousOn (fun y : ℝ => (P.FP l (i * P.k) N y).re) (Icc P.lo P.hi))
    (hsup : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop,
      Real.exp (-(A * P.family.V (i * P.k))) ≤
        sSup ((fun y : ℝ => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi)) :
    FloorGoal P := by
  obtain ⟨A, hA⟩ := hsup
  refine ⟨A, fun l i => ?_⟩
  filter_upwards [hcont l i, hA l i] with N hcN hsupN
  have hne : (Icc P.lo P.hi).Nonempty := ⟨P.lo, left_mem_Icc.2 hlh⟩
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcN
  refine ⟨y₀, hy₀, hsupN.trans ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-- Exact equivalence between `Schedules.Estimates.floor` and the supremum lower bound
under continuity on the compact interval `Icc P.lo P.hi`. -/
theorem floor_iff_sup_lower (P : Schedules) (hlh : P.lo ≤ P.hi)
    (hcont : ∀ l i, ∀ᶠ N in atTop,
      ContinuousOn (fun y : ℝ => (P.FP l (i * P.k) N y).re) (Icc P.lo P.hi)) :
    FloorGoal P ↔
      ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop,
        Real.exp (-(A * P.family.V (i * P.k))) ≤
          sSup ((fun y : ℝ => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun l i => ?_⟩
    filter_upwards [hcont l i, hA l i] with N hcN ⟨y, hy, hlow⟩
    have hbdd : BddAbove ((fun x : ℝ => (P.FP l (i * P.k) N x).re) '' Icc P.lo P.hi) :=
      (isCompact_Icc.image_of_continuousOn hcN).bddAbove
    exact hlow.trans (le_csSup hbdd ⟨y, hy, rfl⟩)
  · exact floor_of_sup_lower P hlh hcont

/-- Margin variant of `floor_of_sup_lower` without any continuity or boundedness
hypothesis, with constant `A + 1` (if the image were unbounded above, `sSup = 0`
in `ℝ`, contradicting `Real.exp _ ≤ sSup _`). -/
theorem floor_of_sup_lower_eps (P : Schedules) (hlh : P.lo ≤ P.hi)
    (hsup : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop,
      Real.exp (-(A * P.family.V (i * P.k))) ≤
        sSup ((fun y : ℝ => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi)) :
    FloorGoal P := by
  obtain ⟨A, hA⟩ := hsup
  refine ⟨A + 1, fun l i => ?_⟩
  set V : ℝ := P.family.V (i * P.k)
  have hlt : Real.exp (-((A + 1) * V)) < Real.exp (-(A * V)) := by
    apply Real.exp_lt_exp.2
    have := volume_one P (i * P.k)
    linarith
  filter_upwards [hA l i] with N hsupN
  have hne : ((fun y : ℝ => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi).Nonempty :=
    ⟨_, ⟨P.lo, left_mem_Icc.2 hlh, rfl⟩⟩
  have hstep : Real.exp (-((A + 1) * V)) <
      sSup ((fun y : ℝ => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi) := lt_of_lt_of_le hlt hsupN
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hne hstep
  exact ⟨y, hy, hy_gt.le⟩

/-- Convenience corollary deriving continuity on `Icc P.lo P.hi` directly from
the holomorphicity clause of `Schedules.Estimates.size`. -/
theorem floor_of_size_sup_lower (P : Schedules) (hlo : 0 ≤ P.lo) (hlh : P.lo ≤ P.hi)
    (hhi : P.hi ≤ P.R / 8) (hR : 0 < P.R)
    (hdiff : ∀ l i, ∀ᶠ N in atTop,
      DifferentiableOn ℂ (P.FP l (i * P.k) N) (Metric.ball 0 P.R))
    (hsup : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop,
      Real.exp (-(A * P.family.V (i * P.k))) ≤
        sSup ((fun y : ℝ => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi)) :
    FloorGoal P := by
  refine floor_of_sup_lower P hlh (fun l i => (hdiff l i).mono fun N hd => ?_) hsup
  refine Complex.continuous_re.comp_continuousOn
    (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy => ?_)
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hlo.trans hy.1)]
  linarith [hy.2]

end
end TargetFloor
