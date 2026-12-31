import SeaRatio.Mistake

/-! Transfer the optimal binary error within each recorded sigma algebra. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
  {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)
include ht hu hm

theorem risk_range :
    let B := (amplitude (tuned r t ht hu) / 2 - recovered (tuned r t ht hu) x i l a b m) / 2
    (1 - increment r 0 t) * optimum r a b m ≤ B ∧
    B ≤ (1 - increment r 0 t) * optimum r a b m + increment r 0 t * (ceiling / 2) := by
  have v := best_prediction (tuned_rho r t ht hu) x i l a b hm
  have z := least_loss r a b hm
  have l := sub_nonneg.mpr (fraction_range r le_rfl ht.le hu).2.le
  constructor
  · obtain ⟨q,hq,bq,e⟩ := v.1
    exact (mul_le_mul_of_nonneg_left (z.2 ⟨q,hq,bq,rfl⟩) l).trans
      ((mistake_range r a b ht hu q).1.trans_eq e)
  · obtain ⟨q,hq,bq,e⟩ := z.1
    rw [← e]
    exact (v.2 ⟨q,hq,bq,rfl⟩).trans (mistake_range r a b ht hu q).2

theorem regret_range (q : Test) :
    |excess (tuned r t ht hu) x i l a b m q -
      (1 - increment r 0 t) * (lost r a b q - optimum r a b m)| ≤
      increment r 0 t * (ceiling / 2) := by
  obtain ⟨lo,hi⟩ := mistake_range r a b ht hu q
  obtain ⟨a₁,a₂⟩ := risk_range r x i l a b ht hu hm
  unfold excess
  exact abs_le.mpr ⟨by linarith only [lo,a₂], by linarith only [hi,a₁]⟩

theorem trained_transfer (q : Test)
    (optimal : excess (tuned r t ht hu) x i l a b m q = 0) :
    lost r a b q ≤ optimum r a b m +
      (SeaZero.volume r t / SeaZero.volume r 0 - 1) * (ceiling / 2) := by
  have e := (abs_le.mp (regret_range r x i l a b ht hu hm q)).1
  rw [optimal] at e
  have v := normalizer r ht hu
  have p := volume_pos r
  have eq : 1 - increment r 0 t = SeaZero.volume r 0 / SeaZero.volume r t := by
    unfold increment
    field_simp
  rw [eq,increment] at e
  rw [zero_sub,neg_le_neg_iff,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right v] at e
  rw [← sub_le_iff_le_add',div_sub_one p.ne',div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [e]

#print axioms XuGap.SeaRatio.risk_range
#print axioms XuGap.SeaRatio.regret_range
#print axioms XuGap.SeaRatio.trained_transfer

end XuGap.SeaRatio
