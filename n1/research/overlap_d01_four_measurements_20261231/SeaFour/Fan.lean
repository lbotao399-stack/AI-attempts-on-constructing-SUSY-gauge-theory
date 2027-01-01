import SeaFour.Variation

/-! One envelope for every choice of projected left coefficients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
variable {n : ℕ} [NeZero n] {ι : Type*} (I : Finset ι) (F : ι → Row n)
variable (U : Config n) (t c : ℝ)
def fan :=
  (SeaLocal.weight t c + 1) * Real.sqrt (∑ i ∈ I, component U (dual (F i)) c ^ 2)

theorem fan_nn : 0 ≤ fan I F U t c :=
  mul_nonneg (add_nonneg (SeaLocal.weight_nonneg _ _) zero_le_one) (Real.sqrt_nonneg _)

theorem fan_sq :
    fan I F U t c ^ 2 = ∑ i ∈ I,
      ((SeaLocal.weight t c + 1) * component U (dual (F i)) c)^2 := by
  rw [fan,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_pow _ _ _).symm

theorem fan_bound (k : Row n) (v : ι → ℂ) (h : ∑ i ∈ I, ‖v i‖^2 ≤ 1) :
    bill U (synthesis I F v) k c t ≤ fan I F U t c * component U (dual k) c := by
  rw [bill,gain,← mul_assoc,fan]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (SeaLocal.weight_nonneg _ _) zero_le_one)
  apply Real.le_sqrt_of_sq_le
  simp only [SeaLocal.component,dual_sum,map_sum,map_smul]
  exact SeaIsotropy.contraction I v _ h

#print axioms XuGap.SeaFour.fan
#print axioms XuGap.SeaFour.fan_nn
#print axioms XuGap.SeaFour.fan_sq
#print axioms XuGap.SeaFour.fan_bound

end XuGap.SeaFour
