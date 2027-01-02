import TargetThinPressure.Center

/-! One mass schedule for every fixed order. The product contains the original massless divisor exactly once. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
open TargetThinPolynomials TargetThinVolume TargetReconstruction Filter Topology
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m : ℕ} {c : SU2 → ℝ} {β' : ℕ → ℕ → ℝ}
  {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
def witness (hc : IsCutoff c) (K : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ t : ℕ → ℝ, (∀ᶠ n in atTop, 0 < t n ∧ t n ≤ 1) ∧
    slow (fun n => (K m n : ℝ)) (fun n => (t n)⁻¹) ∧
    slow (fun n => (K m n : ℝ)) (fun n => ratio (K m n) (β' m n) hc (t n))

theorem centered_of_witness {hc : IsCutoff c}
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (h : witness hc K β' m) (q : ℕ) :
    centerAt c K β' m q := by
  obtain ⟨t,ht,hi,hr⟩ := h
  have hb := (((slow.const hk (1:ℝ)).add hi hk).pow hk (q / 2)).mul hr
  refine ⟨_,hb,?_⟩
  filter_upwards [ht] with n hn
  have hrn := ratio_nonneg (K m n) (β' m n) hc hn.1.le hn.2
  exact ⟨mul_nonneg (pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hn.1.le)) _) hrn,
    centered_variation (β' m n) hc hn.1 hn.2⟩

end
end TargetThinPressure

#print axioms TargetThinPressure.witness
#print axioms TargetThinPressure.centered_of_witness
