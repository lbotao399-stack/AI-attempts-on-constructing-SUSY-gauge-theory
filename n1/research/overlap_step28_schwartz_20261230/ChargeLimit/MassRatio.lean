import ChargeLimit.MassPartition
import ChargeLimit.MassPressure

/-! The ratio retains a minimum logarithmic slope in squared mass.
This is independent of the Wilson coupling and the cutoff function. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure
variable {s m : ℝ}

theorem partition_gap (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c)
    (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) :
    partition N β c s * Real.exp ((m^2-s^2) * rate N) ≤ partition N β c m := by
  rw [partition,partition,← integral_mul_const]
  apply integral_mono ((integrable_marginal N β hc ⟨hs,ht.trans hl⟩).mul_const _)
    (integrable_marginal N β hc ⟨hs.trans ht,hl⟩)
  intro U
  by_cases hu : wilsonWeight β c U = 0
  · simp [marginal,hu]
  change marginal β c s U * _ ≤ marginal β c m U
  simp only [marginal,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (vacuum_gap _ _ ((wilsonFamily N β hc).regular U hu) hN hs ht hl)
    ((wilsonFamily N β hc).nonneg U)

theorem ratio_gap (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c)
    (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) :
    ratio N β c s * Real.exp ((m^2-s^2) * rate N) ≤ ratio N β c m := by
  rw [ratio,ratio,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (partition_gap hN β hc hs ht hl) (comparison N β hc).1.le

theorem ratio_lower (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c)
    (hm : m ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (m^2 * rate N) ≤ ratio N β c m := by
  have he := ratio_gap hN β hc le_rfl hm.1 hm.2
  rwa [ratio_zero N β hc,one_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at he

theorem ratio_strict (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) :
    StrictMonoOn (ratio N β c) (Set.Icc 0 1) := by
  intro s hs m hm ht
  refine lt_of_lt_of_le ?_ (ratio_gap hN β hc hs.1 ht.le hm.2)
  apply lt_mul_of_one_lt_right (zero_lt_one.trans_le (range_ratio N β hc hs).1)
  apply Real.one_lt_exp_iff.mpr
  exact mul_pos (by nlinarith [hs.1]) (by unfold rate; positivity)

end ChargeLimit.MassBound
