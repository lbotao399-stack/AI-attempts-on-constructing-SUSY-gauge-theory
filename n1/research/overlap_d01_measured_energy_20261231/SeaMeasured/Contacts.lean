import SeaMeasured.Envelope

/-! Charge partners need an independent counting bound for the unit contact. -/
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
variable {n : ℕ} [NeZero n] {ι : Type*} (I : Finset ι) (F : ι → Row n)
variable (U : Config n) {t D : ℝ}
def contractionAt (p : Scan I U t D) (c : ℝ) :=
  contactAt U (synthesis I F (p.coeff c)) (p.right c) c

theorem contact_count (p : Scan I U t D) :
    ∑ c ∈ spectrumRows U, ‖contractionAt I F U p c‖ ≤
      ((∑ i ∈ I, ‖col (F i)‖^2)+D)/2 := by
  have a : ∑ c ∈ spectrumRows U, SeaLocal.component U (dual (synthesis I F (p.coeff c))) c ^ 2 ≤
      ∑ i ∈ I, ‖col (F i)‖^2 := by
    apply le_trans (b:=∑ c ∈ spectrumRows U, ∑ i ∈ I, SeaLocal.component U (dual (F i)) c ^ 2)
    · apply Finset.sum_le_sum
      intro c hc
      simp only [SeaLocal.component,dual_sum,map_sum,map_smul]
      exact SeaIsotropy.contraction I (p.coeff c) _ (p.unit c hc)
    rw [Finset.sum_comm]
    apply le_of_eq
    exact Finset.sum_congr rfl fun i _ => by rw [← dual_norm,← parseval U (dual (F i))];rfl
  apply le_trans (b:=∑ c ∈ spectrumRows U,
    (SeaLocal.component U (dual (synthesis I F (p.coeff c))) c ^ 2 +
      SeaLocal.component U (dual (p.right c)) c ^ 2)/2)
  · refine Finset.sum_le_sum fun c _ => (contact_bound U (synthesis I F (p.coeff c)) (p.right c) c).trans ?_
    have q := sq_nonneg (SeaLocal.component U (dual (synthesis I F (p.coeff c))) c -
      SeaLocal.component U (dual (p.right c)) c)
    linarith only [q]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add a p.total) (by norm_num)

#print axioms XuGap.SeaMeasured.contractionAt
#print axioms XuGap.SeaMeasured.contact_count

end XuGap.SeaMeasured
