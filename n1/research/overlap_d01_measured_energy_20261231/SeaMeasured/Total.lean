import SeaMeasured.Spent

/-! The sum may maximize the two conventions separately at every height. -/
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
def spentTotal (b : ℝ → ℂ) :=
  ∑ c ∈ spectrumRows U, bothLengths r (restoredAt r I F U p c (b c)) (p.size c) (p.mass c)

include ht hu

theorem total_spend {b : ℝ → ℂ} (hb : ∀ c ∈ spectrumRows U, ‖b c‖ ≤ 1)
    {G : ℝ} (hg : (massSq r I F + D)/2 ≤ G) :
    spentTotal r I F U p b ≤ travel r I F U p +
      (t + increment r 0 t) * splitBound (density r t U) (SeaIsotropy.aggregate r I F t U) D 1 +
        spent r U t * G := by
  have d := add_nonneg ht.le (fraction_range r le_rfl ht.le hu).1
  apply (Finset.sum_le_sum (s:=spectrumRows U)
    (fun c hc => cell_spend r I F U ht hu p hc (hb c hc))).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (SeaChiral.sum_price r I F U ht hu one_pos p) d))
    (mul_le_mul_of_nonneg_left ((contact_count I F U p).trans hg) (spent_nn r U ht hu))

omit ht in
theorem read_actual (c m : ℝ) (hm : m ∈ Set.Icc 0 t) :
    restoredAt r I F U p c (-1) m =
    originalWord r (synthesis I F (p.coeff c)) (p.right c) U c m := by
  rw [restored r _ _ U c hm.1 (hm.2.trans hu),restoredAt,neg_one_mul]
  rfl

#print axioms XuGap.SeaMeasured.spentTotal
#print axioms XuGap.SeaMeasured.total_spend
#print axioms XuGap.SeaMeasured.read_actual

end XuGap.SeaMeasured
