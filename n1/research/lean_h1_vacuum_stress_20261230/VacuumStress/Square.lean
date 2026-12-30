import VacuumStress.Heat

/-! A single positive vacuum measurement and its exact null space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointSpectrum H}

def square (J : JointSpectrum H) (t : ℝ) (v : H) : ℝ :=
  (⟪v,heat J t v⟫_ℂ).re

theorem square_eq (J : JointSpectrum H) {t : ℝ} (ht : 0 ≤ t) (v : H) :
    square J t v = ‖heat J (t/2) v‖^2 := by
  rw [square,heat_square J ht,Complex.ofReal_re]

theorem square_nonneg (J : JointSpectrum H) {t : ℝ} (ht : 0 ≤ t) (v : H) :
    0 ≤ square J t v := by
  rw [square_eq J ht]
  exact sq_nonneg _

theorem heat_injective (J : JointSpectrum H) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (heat J t) := by
  intro x y hxy
  have h (m : ℕ) : J.cut m x = J.cut m y := by
    rw [← heat_band J ht m,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hxy]
  exact tendsto_nhds_unique (J.cut_tendsto x) ((J.cut_tendsto y).congr (fun m => (h m).symm))

theorem square_zero (J : JointSpectrum H) {t : ℝ} (ht : 0 ≤ t) (v : H) :
    square J t v = 0 ↔ v = 0 := by
  rw [square_eq J ht,sq_eq_zero_iff,norm_eq_zero]
  exact ⟨fun h => heat_injective J (show 0 ≤ t/2 by positivity) (h.trans (map_zero _).symm),
    fun h => by rw [h,map_zero]⟩

#print axioms XuGap.VacuumStress.square
#print axioms XuGap.VacuumStress.square_eq
#print axioms XuGap.VacuumStress.square_nonneg
#print axioms XuGap.VacuumStress.heat_injective
#print axioms XuGap.VacuumStress.square_zero

end XuGap.VacuumStress
