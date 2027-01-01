import SeaMeasured.ThroughZero

/-! Each height can use its own contact multiplier and its own convention for the divisor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (U : r.gaugeConfig) {t D : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (p : Scan I U t D)
def spent (t : ℝ) :=
  density r t U - density r 0 U + increment r 0 t * density r t U

def restoredAt (c : ℝ) (b : ℂ) :=
  physical r U (rawAt r I F U p c) (b * contractionAt I F U p c)

def bothLengths (r : FixedRegulator) (f : ℝ → ℂ) (n : ℕ) (q : ℕ → ℝ) :=
  max (length f n q) (length (fun x => (factorAt r x : ℂ)*f x) n q)

include ht hu

theorem spent_nn : 0 ≤ spent r U t :=
  add_nonneg (sub_nonneg.mpr (baseline r U ht hu))
    (mul_nonneg (fraction_range r le_rfl ht.le hu).1 (density_nn r U ht hu))

theorem cell_spend {c : ℝ} (hc : c ∈ spectrumRows U) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    bothLengths r (restoredAt r I F U p c b) (p.size c) (p.mass c) ≤
      length (rawAt r I F U p c) (p.size c) (p.mass c) +
        (t + increment r 0 t)*priceAt r I F U 1 p c +
        spent r U t * ‖contractionAt I F U p c‖ := by
  have a := cell_bound r I F U ht hu one_pos p hc
  have z : ‖b * contractionAt I F U p c‖ ≤ ‖contractionAt I F U p c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have k := (fraction_range r le_rfl ht.le hu).1
  have price := (norm_nonneg _).trans (a 0 ⟨le_rfl,ht.le⟩)
  apply max_le
  · apply (physical_path r U hu _ _ (p.sorted c hc) (p.start c hc) (p.stop c hc)
      _ _ a).trans
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right k) price))
      (mul_le_mul (le_add_of_nonneg_right (mul_nonneg k (density_nn r U ht hu))) z
        (norm_nonneg _) (spent_nn r U ht hu))
  · apply (physical_tuned r U hu _ _ (p.sorted c hc) (p.start c hc) (p.stop c hc)
      _ _ a).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left z (spent_nn r U ht hu))

#print axioms XuGap.SeaMeasured.spent
#print axioms XuGap.SeaMeasured.restoredAt
#print axioms XuGap.SeaMeasured.bothLengths
#print axioms XuGap.SeaMeasured.spent_nn
#print axioms XuGap.SeaMeasured.cell_spend

end XuGap.SeaMeasured
