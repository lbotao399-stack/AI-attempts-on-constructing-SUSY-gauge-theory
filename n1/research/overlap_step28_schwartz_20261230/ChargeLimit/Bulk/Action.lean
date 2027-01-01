import ChargeLimit.Bulk.Scale

/-! Uniform mean Wilson action per coarse cell in the signed vacuum. All fields in the standard restricted integral meet the same ceiling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def mean (β : ℝ) (c : SU2 → ℝ) (f : GaugeField (N*2) → ℝ) :=
  (∫ U, f U * Contact.density β c U ∂gaugeMeasure (N*2)) / fermionic N β c

lemma average_action (H : Estimates c) (N : ℕ+) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β) :
    β/2 * mean (N:=N) β c action ≤ charge H N β := by
  rw [mean,← mul_div_assoc,div_le_iff₀ (Minor.comparison N β hc).1]
  exact energy H N hc hb

lemma rate (H : Estimates c) (N : ℕ+) (hb : 0 < β)
    (ha : β/2 * a ≤ charge H N β + count N) :
    a / count N ≤ scale H N β := by
  rw [scale,div_le_div_iff₀ (Vpos _) (mul_pos hb (Vpos _))]
  convert mul_le_mul_of_nonneg_right ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Vpos N).le)
    using 1 <;> ring

theorem action_bound (H : Estimates c) (N : ℕ+) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β) :
    0 ≤ mean (N:=N) β c action / count N ∧ mean (N:=N) β c action / count N ≤ scale H N β := by
  refine ⟨div_nonneg (div_nonneg (integral_nonneg (fun _ => mul_nonneg
    (action_nn _) (Contact.density_nonneg hc _))) (Minor.comparison _ β hc).1.le) (Vpos _).le,?_⟩
  exact rate H N (half_beta H hb).1 ((average_action H N hc hb).trans
    (le_add_of_nonneg_right (Vpos N).le))

theorem support (H : Estimates c) (hb : 0 < β)
    (hu : U ∈ (outside H N β (count N))ᶜ) :
    action U / count N ≤ scale H N β :=
  rate H N hb (not_le.mp (show ¬ charge H N β + count N ≤ tilt β U from hu)).le

end ChargeLimit.Bulk
