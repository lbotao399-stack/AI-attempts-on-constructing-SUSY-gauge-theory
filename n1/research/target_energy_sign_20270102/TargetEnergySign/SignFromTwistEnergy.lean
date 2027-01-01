import TargetReconstruction.Statements.EnergyFamily
import TargetReconstruction.Statements.AuxiliaryTwist
import TargetReconstruction.Twisted.FromTwo
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed reductions for `Schedules.Estimates.sign` (Step 30(a), Row 7 of #1639)

This file gives non-circular Lean 4.32 reductions for the `sign` clause of
`TargetReconstruction.Energy.Schedules.Estimates`:
```
∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c →
  ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K → -e ≤ ε
```
without assuming `Energy.SelectionFamily`, `OneInputs`, or `e = 0` for all couplings.

## Proved inputs reused from `origin/main`
* `TargetReconstruction.Energy.twistFromTwo` (`Twisted/FromTwo.lean`): derives `twist` from
  `AuxiliaryTwist`, `Energy.TwistCompared P A`, and `even`.

## Open physical estimates (all passed explicitly as hypotheses, never axiomatized)
* `AuxiliaryTwist` (note: already proved in `TargetReconstruction.Twisted.Positive`, kept explicit
  here so this package stays over the minimal 47-module `TargetReconstruction` closure).
* `Energy.TwistCompared P A` (comparison of physical and auxiliary `Z_A`, `Z_P`).
* `TwistRightWindow`: existence of a right comparison coupling `δ' ∈ Icc P.lo P.hi` with
  `(P.b l i (c j) δ').re = (P.b l i (c j) δ).re + h` and a (possibly `(l,i,δ,c)`-dependent)
  positive floor `m ≤ (P.F l i (c j) δ').re`.
  **Boundary note:** as `δ → P.hi⁻`, a uniform `h > 0` keeping `δ' ∈ Icc P.lo P.hi` cannot exist
  when `b` is bounded in slope on `[lo, hi]`. For that boundary regime we also prove
  `sign_of_uniform_right_cap`, which accepts any right-hand ratio cap `q (β + h) ≤ exp (α * V i)`
  (e.g. from extending `twist` slightly past `hi` inside `[lo, R/8]`).
* `LogCurvatureLower`: one-sided lower slope bound on `logDeriv (q l i (c j))`, i.e.
  `t ↦ logDeriv q t + (C₂ * V i) * t` is monotone on `[β, β + h]` (implied by
  `(log q)'' ≥ -C₂ * V i`; `C₂ = 0` is log-convexity).
* `LowerTailRatio`: a uniform-in-`(i, δ, c)` lower bound `exp (-B) ≤ r` on the limiting ratio `r`
  whenever `H ≤ K`.
* `DirectEnergyTail`: the trace-identity style finite-volume bound `-en ≤ tail`.

No theorem here uses `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, or `native_decide`.
-/

namespace TargetEnergySign
open Filter Set Topology Real TargetReconstruction TargetReconstruction.Energy
noncomputable section

/-! ## 1. Volume growth and `twist` ratio bounds -/

/-- The lattice volume `V i = (P.p i / P.p 0)^4` tends to `+∞` as `i → ∞`. -/
theorem volume_tendsto_atTop (P : Schedules) : Tendsto P.family.V atTop atTop := by
  have hp0 : 0 < P.p 0 := P.period 0
  have hdiv : Tendsto (fun i => P.p i / P.p 0) atTop atTop :=
    P.periods.atTop_div_const hp0
  change Tendsto (fun i => (P.p i / P.p 0) ^ 4) atTop atTop
  exact (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hdiv

/-- `V i ≥ 1` for every period index `i`. -/
theorem volume_one_le (P : Schedules) (i : ℕ) : 1 ≤ P.family.V i :=
  one_le_pow₀ ((one_le_div (P.period 0)).2 (P.first i))

/-- `V i > 0` for every period index `i`. -/
theorem volume_pos (P : Schedules) (i : ℕ) : 0 < P.family.V i :=
  lt_of_lt_of_le zero_lt_one (volume_one_le P i)

/-- `81 * V i ≤ V (i + P.k)` directly from `P.third`. -/
theorem volume_step (P : Schedules) (i : ℕ) : 81 * P.family.V i ≤ P.family.V (i + P.k) := by
  have h : 3 * (P.p i / P.p 0) ≤ P.p (i + P.k) / P.p 0 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (P.third i) (P.period 0).le
  have h0 : 0 ≤ P.p i / P.p 0 := (div_pos (P.period i) (P.period 0)).le
  change 81 * (P.p i / P.p 0) ^ 4 ≤ (P.p (i + P.k) / P.p 0) ^ 4
  calc 81 * (P.p i / P.p 0) ^ 4 = (3 * (P.p i / P.p 0)) ^ 4 := by ring
    _ ≤ (P.p (i + P.k) / P.p 0) ^ 4 := pow_le_pow_left₀ (by positivity) h 4

/-- `twist` for all schedules from `AuxiliaryTwist`, `TwistCompared`, and `even`
(direct invocation of `TargetReconstruction.Energy.twistFromTwo`). -/
theorem twist_of_auxiliary (T : AuxiliaryTwist) (P : Schedules) (A : AuxNumbers)
    (heven : ∀ i, ∀ᶠ N in atTop, Even (P.n 0 i N).val) (hcmp : TwistCompared P A) :
    ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε :=
  Energy.twistFromTwo T P A heven hcmp

/-- From `twist` and a positive lower floor `m ≤ (P.F l i N δ').re` along `c`, the ratio
`rat l i (c j) δ'` is eventually bounded above by `1 + η` for any `η > 0`. -/
theorem ratio_le_one_add_of_twist (P : Schedules)
    (htwist : ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop,
      (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε)
    {l i : ℕ} {δ' : ℝ} (hδ' : δ' ∈ Icc P.lo P.hi)
    {c : ℕ → ℕ} (hc : StrictMono c)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ᶠ j in atTop, m ≤ (P.F l i (c j) δ').re)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, (P.family.slice l).rat i (c j) δ' ≤ 1 + η := by
  have htw := hc.tendsto_atTop.eventually (htwist l i δ' hδ' (η * m) (mul_pos hη hm))
  filter_upwards [htw, hfloor] with j hFP hF
  have hFpos : 0 < (P.F l i (c j) δ').re := lt_of_lt_of_le hm hF
  have hrat : (P.family.slice l).rat i (c j) δ' = (P.FP l i (c j) δ').re / (P.F l i (c j) δ').re := by
    change partitionP (P.n l i (c j)) P.c (P.b l i (c j) δ').re /
      partitionA (P.n l i (c j)) P.c (P.b l i (c j) δ').re = _
    rw [P.F_eq l i (c j) δ' hδ', P.FP_eq l i (c j) δ' hδ', Complex.ofReal_re, Complex.ofReal_re,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [hrat, div_le_iff₀ hFpos]
  nlinarith

/-- In particular, `twist` + any positive floor `m` gives `rat ≤ 2` eventually along `c`. -/
theorem ratio_le_two_of_twist (P : Schedules)
    (htwist : ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop,
      (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε)
    {l i : ℕ} {δ' : ℝ} (hδ' : δ' ∈ Icc P.lo P.hi)
    {c : ℕ → ℕ} (hc : StrictMono c)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ᶠ j in atTop, m ≤ (P.F l i (c j) δ').re) :
    ∀ᶠ j in atTop, (P.family.slice l).rat i (c j) δ' ≤ 2 := by
  have h := ratio_le_one_add_of_twist P htwist hδ' hc hm hfloor one_pos
  exact h.mono fun j hj => by linarith

/-! ## 2. Real-analytic one-sided secant bound for `logDeriv` -/

/-- If `q > 0` is differentiable on `[β, β + h]` (`h > 0`) and `t ↦ logDeriv q t + M * t` is
monotone on `[β, β + h]` (for example when `(log q)'' ≥ -M`), then
`logDeriv q β ≤ (log (q (β + h)) - log (q β)) / h + M * h / 2`.
Note that `M` may be any real number; `M = 0` is the log-convex case. -/
theorem logDeriv_le_secant_of_mono_shift {q : ℝ → ℝ} {β h M : ℝ} (hh : 0 < h)
    (hpos : ∀ t ∈ Icc β (β + h), 0 < q t)
    (hdiff : ∀ t ∈ Icc β (β + h), DifferentiableAt ℝ q t)
    (hmono : MonotoneOn (fun t => logDeriv q t + M * t) (Icc β (β + h))) :
    logDeriv q β ≤ (Real.log (q (β + h)) - Real.log (q β)) / h + M * h / 2 := by
  let f : ℝ → ℝ := fun t => Real.log (q t) + M / 2 * t ^ 2
  have hf_deriv : ∀ t ∈ Icc β (β + h), HasDerivAt f (logDeriv q t + M * t) t := by
    intro t ht
    have hlog : HasDerivAt (fun s => Real.log (q s)) (logDeriv q t) t := by
      have h1 := (hdiff t ht).hasDerivAt.log (hpos t ht).ne'
      simpa only [logDeriv_apply] using h1
    have hquad : HasDerivAt (fun s => M / 2 * s ^ 2) (M * t) t := by
      have h2 := (hasDerivAt_pow 2 t).const_mul (M / 2)
      have heq : M / 2 * ((2 : ℕ) * t ^ (2 - 1)) = M * t := by push_cast; ring
      rwa [heq] at h2
    exact hlog.add hquad
  have hf_cont : ContinuousOn f (Icc β (β + h)) := fun t ht =>
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (Ioo β (β + h)) := fun t ht =>
    (hf_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (by linarith : β < β + h) hf_cont hf_diff
  have hdξ : deriv f ξ = logDeriv q ξ + M * ξ := (hf_deriv ξ (Ioo_subset_Icc_self hξ)).deriv
  have hle : logDeriv q β + M * β ≤ (f (β + h) - f β) / ((β + h) - β) := by
    rw [← hslope, hdξ]
    exact hmono ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hξ) hξ.1.le
  have hsimp : (f (β + h) - f β) / ((β + h) - β) =
      (Real.log (q (β + h)) - Real.log (q β)) / h + M * β + M * h / 2 := by
    dsimp only [f]
    field_simp [hh.ne']
    ring
  linarith

/-- Specialization of `logDeriv_le_secant_of_mono_shift` when `logDeriv q` is itself monotone
(log-convex `q`, `M = 0`). -/
theorem logDeriv_le_secant_of_mono_logDeriv {q : ℝ → ℝ} {β h : ℝ} (hh : 0 < h)
    (hpos : ∀ t ∈ Icc β (β + h), 0 < q t)
    (hdiff : ∀ t ∈ Icc β (β + h), DifferentiableAt ℝ q t)
    (hmono : MonotoneOn (logDeriv q) (Icc β (β + h))) :
    logDeriv q β ≤ (Real.log (q (β + h)) - Real.log (q β)) / h := by
  have hm : MonotoneOn (fun t => logDeriv q t + 0 * t) (Icc β (β + h)) := by
    simpa using hmono
  simpa using logDeriv_le_secant_of_mono_shift hh hpos hdiff hm

/-- Deriving `MonotoneOn (fun t => logDeriv q t + M * t)` from a lower bound on the second
logarithmic derivative `∀ t ∈ Ioo β (β + h), -M ≤ deriv (logDeriv q) t`. -/
theorem mono_shift_of_second_deriv_lower {q : ℝ → ℝ} {β h M : ℝ}
    (hcont : ContinuousOn (logDeriv q) (Icc β (β + h)))
    (hdiff : DifferentiableOn ℝ (logDeriv q) (Ioo β (β + h)))
    (hlower : ∀ t ∈ Ioo β (β + h), -M ≤ deriv (logDeriv q) t) :
    MonotoneOn (fun t => logDeriv q t + M * t) (Icc β (β + h)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc β (β + h))
  · exact hcont.add (continuous_const.mul continuous_id).continuousOn
  · rw [interior_Icc]
    exact hdiff.add (differentiable_const _ |>.mul differentiable_id).differentiableOn
  · intro t ht
    rw [interior_Icc] at ht
    have h1 : deriv (fun s => logDeriv q s + M * s) t = deriv (logDeriv q) t + M := by
      have hd1 := (hdiff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      have hd2 : HasDerivAt (fun s => M * s) M t := by
        simpa using (hasDerivAt_id t).const_mul M
      exact (hd1.add hd2).deriv
    rw [h1]
    linarith [hlower t ht]

/-- Sharpness witness: on `q(t) = exp (-(M / 2) * t^2)`, the bound in
`logDeriv_le_secant_of_mono_shift` is an exact equality. -/
theorem logDeriv_secant_sharp (β h M : ℝ) (hh : 0 < h) :
    let q : ℝ → ℝ := fun t => Real.exp (-(M / 2) * t ^ 2)
    logDeriv q β = (Real.log (q (β + h)) - Real.log (q β)) / h + M * h / 2 := by
  intro q
  have hq : HasDerivAt q (q β * (-(M * β))) β := by
    have h1 := ((hasDerivAt_pow 2 β).const_mul (-(M / 2))).exp
    convert h1 using 1
    dsimp only [q]; ring
  have hld : logDeriv q β = -(M * β) := by
    rw [logDeriv_apply, hq.deriv, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [hld]
  dsimp only [q]
  simp only [Real.log_exp]
  field_simp [hh.ne']
  ring

/-! ## 3. Deriving `Schedules.Estimates.sign` -/

/-- Exact statement of `TargetReconstruction.Energy.Schedules.Estimates.sign`, isolated for
compositional verification. -/
def SignClause (P : Schedules) : Prop :=
  ∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c →
    ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K → -e ≤ ε

/-- Core elementary inequality converting a ratio lower bound, a ratio upper bound, and a
one-sided curvature bound into `-en ≤ ε`. -/
theorem neg_en_le_of_ratio_bounds (P : Schedules) {l i N : ℕ} {δ h C₂ B_lo B_hi : ℝ}
    (hh : 0 < h)
    (hpos : ∀ t ∈ Icc (P.b l i N δ).re ((P.b l i N δ).re + h), 0 < P.family.q l i N t)
    (hdiff : ∀ t ∈ Icc (P.b l i N δ).re ((P.b l i N δ).re + h), DifferentiableAt ℝ (P.family.q l i N) t)
    (hmono : MonotoneOn (fun t => logDeriv (P.family.q l i N) t + C₂ * P.family.V i * t)
      (Icc (P.b l i N δ).re ((P.b l i N δ).re + h)))
    (hlo : Real.exp (-B_lo) ≤ P.family.q l i N (P.b l i N δ).re)
    (hhi : P.family.q l i N ((P.b l i N δ).re + h) ≤ Real.exp B_hi) :
    -((P.family.slice l).en i N δ) ≤
      (3 / (4 * Real.pi ^ 2)) * ((B_hi + B_lo) / (h * P.family.V i) + C₂ * h / 2) := by
  set β := (P.b l i N δ).re
  set V := P.family.V i
  have hV : 0 < V := volume_pos P i
  have hsec := logDeriv_le_secant_of_mono_shift hh hpos hdiff hmono
  have hlog_lo : -B_lo ≤ Real.log (P.family.q l i N β) := by
    calc -B_lo = Real.log (Real.exp (-B_lo)) := (Real.log_exp _).symm
      _ ≤ Real.log (P.family.q l i N β) := Real.log_le_log (Real.exp_pos _) hlo
  have hlog_hi : Real.log (P.family.q l i N (β + h)) ≤ B_hi := by
    have hq_pos : 0 < P.family.q l i N (β + h) := hpos (β + h) ⟨by linarith, le_rfl⟩
    calc Real.log (P.family.q l i N (β + h)) ≤ Real.log (Real.exp B_hi) :=
          Real.log_le_log hq_pos hhi
      _ = B_hi := Real.log_exp _
  have hld : logDeriv (P.family.q l i N) β ≤ (B_hi + B_lo) / h + C₂ * V * h / 2 := by
    have hnum : Real.log (P.family.q l i N (β + h)) - Real.log (P.family.q l i N β) ≤ B_hi + B_lo := by
      linarith
    have hdiv : (Real.log (P.family.q l i N (β + h)) - Real.log (P.family.q l i N β)) / h ≤
        (B_hi + B_lo) / h := div_le_div_of_nonneg_right hnum hh.le
    linarith
  have hen : -((P.family.slice l).en i N δ) =
      (3 / (4 * Real.pi ^ 2)) * (logDeriv (P.family.q l i N) β / V) := by
    simp only [Model.en, Family.slice, β, V, Schedules.family]
    ring
  rw [hen]
  have hc : 0 < 3 / (4 * Real.pi ^ 2) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  calc logDeriv (P.family.q l i N) β / V
      ≤ ((B_hi + B_lo) / h + C₂ * V * h / 2) / V := div_le_div_of_nonneg_right hld hV.le
    _ = (B_hi + B_lo) / (h * V) + C₂ * h / 2 := by
        field_simp [hh.ne', hV.ne']

/-- **Main reduction (1): `Schedules.Estimates.sign` from `AuxiliaryTwist`, `TwistCompared`,
a right comparison point with positive `F`-floor, a uniform lower-tail ratio bound when `H ≤ K`,
and a one-sided lower slope bound on `logDeriv q`.**

Every open physical estimate is named as an explicit hypothesis:
* `hcmp` (`TwistCompared`),
* `htail` (lower bound `exp (-B) ≤ r` on the limiting ratio when `H ≤ K`),
* `hcurv` (one-sided lower slope `-C₂ * V i` on `logDeriv q` and right point `δ' ∈ Icc lo hi`
  with positive `F`-floor — see the boundary note in the file header for `δ → P.hi⁻`). -/
theorem sign_of_twist_and_secant (T : AuxiliaryTwist) (P : Schedules) (A : AuxNumbers)
    (heven : ∀ i, ∀ᶠ N in atTop, Even (P.n 0 i N).val)
    (hcmp : TwistCompared P A)
    (htail : ∀ l K, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi,
      ∀ c, StrictMono c → ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K →
        Real.exp (-B) ≤ r)
    (hcurv : ∀ l K, ∃ h₀ C₂ : ℝ, 0 < h₀ ∧ 0 < C₂ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c →
        ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K →
          (∃ δ' ∈ Icc P.lo P.hi,
            (∀ᶠ j in atTop, (P.b l i (c j) δ').re = (P.b l i (c j) δ).re + h) ∧
            ∃ m > 0, ∀ᶠ j in atTop, m ≤ (P.F l i (c j) δ').re) ∧
          (∀ᶠ j in atTop,
            (∀ t ∈ Icc (P.b l i (c j) δ).re ((P.b l i (c j) δ).re + h),
              0 < P.family.q l i (c j) t ∧ DifferentiableAt ℝ (P.family.q l i (c j)) t) ∧
            MonotoneOn (fun t => logDeriv (P.family.q l i (c j)) t + C₂ * P.family.V i * t)
              (Icc (P.b l i (c j) δ).re ((P.b l i (c j) δ).re + h)))) :
    SignClause P := by
  have htwist := twist_of_auxiliary T P A heven hcmp
  intro l K ε hε
  obtain ⟨B, hB0, hB⟩ := htail l K
  obtain ⟨h₀, C₂, hh₀, hC₂, hgeom⟩ := hcurv l K
  let h : ℝ := min h₀ (2 * Real.pi ^ 2 * ε / (3 * C₂))
  have hh_pos : 0 < h := lt_min hh₀ (by positivity)
  have hh_le : h ≤ h₀ := min_le_left _ _
  have hcurv_err : (3 / (4 * Real.pi ^ 2)) * (C₂ * h / 2) ≤ ε / 4 := by
    have h1 : h ≤ 2 * Real.pi ^ 2 * ε / (3 * C₂) := min_le_right _ _
    have h2 : 3 * C₂ * h ≤ 2 * Real.pi ^ 2 * ε := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * C₂)
      rwa [mul_div_cancel₀ _ (by positivity : (3 * C₂) ≠ 0)] at this
    have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
    rw [show (3 / (4 * Real.pi ^ 2)) * (C₂ * h / 2) = (3 * C₂ * h) / (8 * Real.pi ^ 2) by ring]
    rw [div_le_iff₀ hpi]
    linarith
  let constC : ℝ := (3 / (4 * Real.pi ^ 2)) * ((B + 2 * Real.log 2) / h)
  have hV_ev : ∀ᶠ i in atTop, constC / (ε / 4) ≤ P.family.V i :=
    (volume_tendsto_atTop P).eventually_ge_atTop _
  filter_upwards [hB, hgeom h hh_pos hh_le, hV_ev] with i hBi hgi hVi
  intro δ hδ c hc H r e hAt hHK
  have hr_lb : Real.exp (-B) ≤ r := hBi δ hδ c hc H r e hAt hHK
  obtain ⟨⟨δ', hδ', hb_eq, m, hm, hfloor⟩, hreg⟩ := hgi δ hδ c hc H r e hAt hHK
  have hrat_hi := ratio_le_two_of_twist P htwist hδ' hc hm hfloor
  have hhalf_lt : Real.exp (-B) / 2 < r := by linarith [Real.exp_pos (-B)]
  have hrat_lo : ∀ᶠ j in atTop, Real.exp (-(B + Real.log 2)) ≤ (P.family.slice l).rat i (c j) δ := by
    have hgt : ∀ᶠ j in atTop, Real.exp (-B) / 2 < (P.family.slice l).rat i (c j) δ :=
      hAt.ratio.eventually (Ioi_mem_nhds hhalf_lt)
    refine hgt.mono fun j hj => ?_
    have heq : Real.exp (-(B + Real.log 2)) = Real.exp (-B) / 2 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2),
        Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
    rw [heq]; exact hj.le
  have hstep_bound : ∀ᶠ j in atTop, -((P.family.slice l).en i (c j) δ) ≤ ε / 2 := by
    filter_upwards [hb_eq, hrat_hi, hrat_lo, hreg] with j hb hhi hlo ⟨hpd, hmono⟩
    have hhi' : P.family.q l i (c j) ((P.b l i (c j) δ).re + h) ≤ Real.exp (Real.log 2) := by
      rw [← hb, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact hhi
    have hbnd := neg_en_le_of_ratio_bounds P hh_pos
      (fun t ht => (hpd t ht).1) (fun t ht => (hpd t ht).2) hmono hlo hhi'
    have hVpos : 0 < P.family.V i := volume_pos P i
    have hvol_err : (3 / (4 * Real.pi ^ 2)) * ((Real.log 2 + (B + Real.log 2)) / (h * P.family.V i)) ≤ ε / 4 := by
      have heq : (3 / (4 * Real.pi ^ 2)) * ((Real.log 2 + (B + Real.log 2)) / (h * P.family.V i)) =
          constC / P.family.V i := by
        dsimp only [constC]; ring
      rw [heq, div_le_iff₀ hVpos]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 4)).1 hVi
      linarith
    have hcurv_eq : (3 / (4 * Real.pi ^ 2)) * ((Real.log 2 + (B + Real.log 2)) / (h * P.family.V i) + C₂ * h / 2) =
        (3 / (4 * Real.pi ^ 2)) * ((Real.log 2 + (B + Real.log 2)) / (h * P.family.V i)) +
        (3 / (4 * Real.pi ^ 2)) * (C₂ * h / 2) := by ring
    linarith
  have hlim : -e ≤ ε / 2 := le_of_tendsto hAt.energy.neg hstep_bound
  linarith

/-- **Main reduction (2): `Schedules.Estimates.sign` from a uniform right-hand ratio cap
`q (β + h) ≤ exp (α * V i)` and one-sided curvature bound (avoids the `δ → P.hi⁻` boundary).**
This covers the regime where the ratio cap `Z_P / Z_A ≤ exp (α * V i)` holds uniformly on a
right step `β + h` (for example from extending `twist` slightly past `P.hi` inside `[lo, R/8]`). -/
theorem sign_of_uniform_right_cap (P : Schedules)
    (hcap : ∀ l K, ∀ ε > 0, ∃ h B : ℝ, 0 < h ∧ 0 ≤ B ∧
      ∃ α C₂ : ℝ, (3 / (4 * Real.pi ^ 2)) * (α / h + C₂ * h / 2) ≤ ε / 2 ∧
      ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c →
        ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K →
          ∀ᶠ j in atTop,
            (∀ t ∈ Icc (P.b l i (c j) δ).re ((P.b l i (c j) δ).re + h),
              0 < P.family.q l i (c j) t ∧ DifferentiableAt ℝ (P.family.q l i (c j)) t) ∧
            MonotoneOn (fun t => logDeriv (P.family.q l i (c j)) t + C₂ * P.family.V i * t)
              (Icc (P.b l i (c j) δ).re ((P.b l i (c j) δ).re + h)) ∧
            Real.exp (-B) ≤ P.family.q l i (c j) (P.b l i (c j) δ).re ∧
            P.family.q l i (c j) ((P.b l i (c j) δ).re + h) ≤ Real.exp (α * P.family.V i)) :
    SignClause P := by
  intro l K ε hε
  obtain ⟨h, B, hh, hB0, α, C₂, hsmall, hdata⟩ := hcap l K ε hε
  let constC : ℝ := (3 / (4 * Real.pi ^ 2)) * (B / h)
  have hV_ev : ∀ᶠ i in atTop, constC / (ε / 2) ≤ P.family.V i :=
    (volume_tendsto_atTop P).eventually_ge_atTop _
  filter_upwards [hdata, hV_ev] with i hdi hVi
  intro δ hδ c hc H r e hAt hHK
  have hstep : ∀ᶠ j in atTop, -((P.family.slice l).en i (c j) δ) ≤ ε := by
    filter_upwards [hdi δ hδ c hc H r e hAt hHK] with j ⟨hpd, hmono, hlo, hhi⟩
    have hbnd := neg_en_le_of_ratio_bounds P hh
      (fun t ht => (hpd t ht).1) (fun t ht => (hpd t ht).2) hmono hlo hhi
    have hVpos : 0 < P.family.V i := volume_pos P i
    have hsplit : (3 / (4 * Real.pi ^ 2)) * ((α * P.family.V i + B) / (h * P.family.V i) + C₂ * h / 2) =
        constC / P.family.V i + (3 / (4 * Real.pi ^ 2)) * (α / h + C₂ * h / 2) := by
      dsimp only [constC]; field_simp [hh.ne', hVpos.ne']; ring
    have hvol_err : constC / P.family.V i ≤ ε / 2 := by
      rw [div_le_iff₀ hVpos]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).1 hVi
      linarith
    linarith
  exact le_of_tendsto hAt.energy.neg hstep

/-- **Main reduction (3): log-convex specialization (`C₂ = 0`).**
When `logDeriv q` is monotone on `[β, β + h]` with `α = 0` (e.g. `Z_P / Z_A ≤ 1`), any fixed
`h > 0` suffices with zero curvature constant `C₂`. -/
theorem sign_of_logConvex_and_cap (P : Schedules)
    (hconv : ∀ l K, ∃ h B : ℝ, 0 < h ∧ 0 ≤ B ∧
      ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c →
        ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K →
          ∀ᶠ j in atTop,
            (∀ t ∈ Icc (P.b l i (c j) δ).re ((P.b l i (c j) δ).re + h),
              0 < P.family.q l i (c j) t ∧ DifferentiableAt ℝ (P.family.q l i (c j)) t) ∧
            MonotoneOn (logDeriv (P.family.q l i (c j)))
              (Icc (P.b l i (c j) δ).re ((P.b l i (c j) δ).re + h)) ∧
            Real.exp (-B) ≤ P.family.q l i (c j) (P.b l i (c j) δ).re ∧
            P.family.q l i (c j) ((P.b l i (c j) δ).re + h) ≤ 1) :
    SignClause P := by
  refine sign_of_uniform_right_cap P fun l K ε hε => ?_
  obtain ⟨h, B, hh, hB, hd⟩ := hconv l K
  refine ⟨h, B, hh, hB, 0, 0, by simp; linarith, hd.mono fun i hi δ hδ c hc H r e hAt hHK => ?_⟩
  filter_upwards [hi δ hδ c hc H r e hAt hHK] with j ⟨hpd, hm, hlo, hhi⟩
  exact ⟨hpd, by simpa using hm, hlo, by simpa using hhi⟩

/-- **Main reduction (4): direct finite-volume energy-tail lower bound** (matching the
trace-identity route of `overlap_vacuum_energy_sign_dec25.md`). -/
theorem sign_of_energy_tail (P : Schedules)
    (htail : ∀ l K, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c →
      ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K →
        ∀ᶠ j in atTop, -((P.family.slice l).en i (c j) δ) ≤ ε) :
    SignClause P := by
  intro l K ε hε
  filter_upwards [htail l K ε hε] with i hi δ hδ c hc H r e hAt hHK
  exact le_of_tendsto hAt.energy.neg (hi δ hδ c hc H r e hAt hHK)

/-! ## 4. Schedule-shift transfer of the energy sign bound -/

/-- Exact relation between the energy densities of adjacent schedules `(l, i + k, N, δ)` and
`(l + 1, i, N + K, δ')` at equal bare coupling (using `P.same`). -/
theorem en_shift_eq (P : Schedules) {l i N : ℕ} {δ δ' : ℝ}
    (hb : (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re) :
    (P.family.slice l).en (i + P.k) N δ =
      (P.family.V i / P.family.V (i + P.k)) * (P.family.slice (l + 1)).en i (N + P.K) δ' := by
  have hq : P.family.q l (i + P.k) N = P.family.q (l + 1) i (N + P.K) := by
    change (fun β => partitionP (P.n l (i + P.k) N) P.c β / partitionA (P.n l (i + P.k) N) P.c β) =
      (fun β => partitionP (P.n (l + 1) i (N + P.K)) P.c β / partitionA (P.n (l + 1) i (N + P.K)) P.c β)
    rw [P.same]
  have hVi : P.family.V i ≠ 0 := (volume_pos P i).ne'
  have hVik : P.family.V (i + P.k) ≠ 0 := (volume_pos P (i + P.k)).ne'
  change -(3 / (4 * Real.pi ^ 2)) * logDeriv (P.family.q l (i + P.k) N) (P.b l (i + P.k) N δ).re /
      P.family.V (i + P.k) =
    (P.family.V i / P.family.V (i + P.k)) *
      (-(3 / (4 * Real.pi ^ 2)) * logDeriv (P.family.q (l + 1) i (N + P.K)) (P.b (l + 1) i (N + P.K) δ').re /
        P.family.V i)
  rw [hq, hb]
  field_simp [hVi, hVik]

/-- Because `81 * V i ≤ V (i + P.k)`, a lower bound `-en ≤ ε` at schedule `l + 1` contracts to
`-en ≤ ε / 81` at schedule `l` whenever the bare couplings match. -/
theorem neg_en_shift_contraction (P : Schedules) {l i N : ℕ} {δ δ' ε : ℝ} (hε : 0 ≤ ε)
    (hb : (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re)
    (hnext : -((P.family.slice (l + 1)).en i (N + P.K) δ') ≤ ε) :
    -((P.family.slice l).en (i + P.k) N δ) ≤ ε / 81 := by
  have hratio_eq := en_shift_eq P hb
  have hVi : 0 < P.family.V i := volume_pos P i
  have hVik : 0 < P.family.V (i + P.k) := volume_pos P (i + P.k)
  have hstep := volume_step P i
  have hfrac_pos : 0 < P.family.V i / P.family.V (i + P.k) := div_pos hVi hVik
  have hfrac_le : P.family.V i / P.family.V (i + P.k) ≤ 1 / 81 := by
    rw [div_le_div_iff₀ hVik (by norm_num : (0 : ℝ) < 81)]
    linarith
  calc -((P.family.slice l).en (i + P.k) N δ)
      = (P.family.V i / P.family.V (i + P.k)) * (-((P.family.slice (l + 1)).en i (N + P.K) δ')) := by
          rw [hratio_eq]; ring
    _ ≤ (P.family.V i / P.family.V (i + P.k)) * ε := mul_le_mul_of_nonneg_left hnext hfrac_pos.le
    _ ≤ (1 / 81) * ε := mul_le_mul_of_nonneg_right hfrac_le hε
    _ = ε / 81 := by ring

/-- **Non-vacuity sanity check:** on the exponential-decay family `q(β) = exp (-(κ * V) * β)` with
`κ ≥ 0`, `logDeriv q` is constant (hence monotone), `q(β + h) ≤ q(β)`, and the normalized energy
is strictly nonnegative `e = (3 / (4π²)) * κ ≥ 0`. -/
theorem exp_decay_model_en_nonneg {κ V β : ℝ} (hκ : 0 ≤ κ) (hV : 0 < V) :
    let q : ℝ → ℝ := fun t => Real.exp (-(κ * V) * t)
    0 ≤ -(3 / (4 * Real.pi ^ 2)) * logDeriv q β / V := by
  intro q
  have hq : HasDerivAt q (q β * (-(κ * V))) β := by
    have hlin : HasDerivAt (fun t : ℝ => -(κ * V) * t) (-(κ * V)) β := by
      simpa using (hasDerivAt_id β).const_mul (-(κ * V))
    exact hlin.exp
  have hld : logDeriv q β = -(κ * V) := by
    rw [logDeriv_apply, hq.deriv, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [hld]
  have : -(3 / (4 * Real.pi ^ 2)) * -(κ * V) / V = (3 / (4 * Real.pi ^ 2)) * κ := by
    field_simp [hV.ne']
  rw [this]
  positivity

end
end TargetEnergySign
