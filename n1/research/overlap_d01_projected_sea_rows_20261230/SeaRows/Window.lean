import SeaRows.Contact
import SeaRows.Cutoff

/-! Physical and massless-label windows with either choice of the marked unit contact. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

include h in
theorem marked_weighted (unit : Bool) (f g : Row n) (w : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ c ∈ spectrumRows U, ‖w c‖ ≤ B * radius m c) :
    ∑ c ∈ spectrumRows U, ‖w c * marked U m unit f g c‖ ≤ B * (‖col f‖ * ‖col g‖) := by
  cases unit
  · apply le_trans _ (weighted_sum (energy_center h) (center_bound h) f g w hB hw)
    apply Finset.sum_le_sum
    intro c _
    rw [norm_mul,norm_mul,marked_norm h]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h.2.1.le)) (norm_nonneg _)
  · simp only [marked_raw h]
    exact weighted_sum (energy_raw h) (raw_bound h) f g w hB hw

include h in
theorem marked_total (unit : Bool) (f g : Row n) :
    ∑ c ∈ spectrumRows U, ‖marked U m unit f g c‖ ≤ ‖col f‖ * ‖col g‖ / m := by
  have hw : ∀ c ∈ spectrumRows U, ‖(1:ℂ)‖ ≤ m⁻¹ * radius m c := by
    intro c _
    rw [norm_one,inv_mul_eq_div,one_le_div h.2.1]
    exact radius_lower h.2.1 h.2.2 _
  simpa only [one_mul,inv_mul_eq_div] using
    marked_weighted h unit f g (fun _ => 1) (inv_nonneg.mpr h.2.1.le) hw

include h in
theorem physical_window (unit : Bool) (f g : Row n) (w : ℝ → ℂ)
    {a b H : ℝ} (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H)
    (hw : ∀ c ∈ spectrumRows U, ‖w c‖ ≤ H * min 1 (radius m c / (a*b))) :
    ∑ c ∈ spectrumRows U, ‖w c * marked U m unit f g c‖ ≤
      H / (a*b) * (‖col f‖ * ‖col g‖) := by
  apply marked_weighted h unit f g w (div_nonneg hH (mul_pos ha hb).le)
  intro c hc
  apply (hw c hc).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hH

include h in
theorem original_window (unit : Bool) (f g : Row n) (w : ℝ → ℂ)
    {a b H : ℝ} (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H)
    (hw : ∀ c ∈ spectrumRows U, ‖w c‖ ≤ H * min 1 (c / (a*b))) :
    ∑ c ∈ spectrumRows U, ‖w c * marked U m unit f g c‖ ≤
      H / (a*b) * (‖col f‖ * ‖col g‖) := by
  apply physical_window h unit f g w ha hb hH
  intro c hc
  exact (hw c hc).trans (mul_le_mul_of_nonneg_left (min_le_min_left _
    (div_le_div_of_nonneg_right (radius_original h hc) (mul_pos ha hb).le)) hH)

include h in
theorem comparison_rows (unit : Bool) (f g : Row n) (w : ℝ → ℂ)
    {a b H C : ℝ} (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H)
    (hw : ∀ c ∈ spectrumRows U, ‖w c‖ ≤ H * min 1 (radius m c / (a*b)))
    (hT : ‖col f‖ * ‖col g‖ ≤ a * C) :
    ∑ c ∈ spectrumRows U, ‖w c * marked U m unit f g c‖ ≤ H / b * C := by
  apply (physical_window h unit f g w ha hb hH hw).trans
  apply (mul_le_mul_of_nonneg_left hT (div_nonneg hH (mul_pos ha hb).le)).trans_eq
  field_simp
  ring

#print axioms XuGap.SeaRows.marked_weighted
#print axioms XuGap.SeaRows.marked_total
#print axioms XuGap.SeaRows.physical_window
#print axioms XuGap.SeaRows.original_window
#print axioms XuGap.SeaRows.comparison_rows

end XuGap.SeaRows
