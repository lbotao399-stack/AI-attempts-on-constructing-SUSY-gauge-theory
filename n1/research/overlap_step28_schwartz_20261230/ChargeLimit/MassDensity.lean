import ChargeLimit.MassPhysical
import ChargeLimit.MinorPartition

/-! The mass-interpolated gauge density and the two endpoints.
The norm is equal to the real Pfaffian itself on the support. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

def marginal (β : ℝ) (c : SU2 → ℝ) (m : ℝ) (U : GaugeField (N*2)) : ℝ :=
  wilsonWeight β c U * ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖

lemma marginal_nonneg (hc : IsCutoff c) (m : ℝ) (U : GaugeField (N*2)) :
    0 ≤ marginal β c m U :=
  mul_nonneg ((wilsonFamily N β hc).nonneg U) (norm_nonneg _)

theorem oriented (hc : IsCutoff c) {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1)
    (U : GaugeField (N*2)) :
    (marginal β c m U : ℂ) =
      wilsonWeight β c U * gluinoIntegral (opposite N) (fermionLinks U) m 0 := by
  rw [marginal,Complex.ofReal_mul]
  by_cases h : wilsonWeight β c U = 0
  · simp [h]
  have hr := (wilsonFamily N β hc).regular U h
  have hp : 0 ≤ gluinoIntegral (opposite N) (fermionLinks U) m 0 := by
    rcases hm.1.eq_or_lt with he|hp
    · rw [← he]
      exact gluino_nonneg _ _ hr
    exact (gluino_pos _ _ hr hp hm.2).le
  have he := Complex.conj_eq_iff_re.mp (gluino_real (opposite N) (fermionLinks U) hr m)
  congr 1
  exact (congrArg Complex.ofReal ((congrArg norm he).symm.trans
    (Complex.norm_of_nonneg (Complex.le_def.mp hp).1))).trans he

lemma marginal_zero (hc : IsCutoff c) (U : GaugeField (N*2)) :
    marginal β c 0 U = density β c U := by
  have he := congrArg Complex.re (oriented (β:=β) hc (m:=0) ⟨le_rfl,zero_le_one⟩ U)
  simpa only [Complex.ofReal_re,Complex.re_ofReal_mul,density] using he

lemma marginal_one (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    marginal β c 1 U = wilsonWeight β c U := by
  simp only [marginal,gluinoIntegral,massive_one,add_zero,div_self charge_ne,
    norm_one,mul_one]

lemma marginal_mono (hc : IsCutoff c) {s m : ℝ} (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1)
    (U : GaugeField (N*2)) : marginal β c s U ≤ marginal β c m U := by
  by_cases h : wilsonWeight β c U = 0
  · simp [marginal,h]
  exact mul_le_mul_of_nonneg_left
    (vacuum_mono _ _ ((wilsonFamily N β hc).regular U h) hs ht hl)
    ((wilsonFamily N β hc).nonneg U)

end ChargeLimit.MassBound
