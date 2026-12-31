import SeaRoster.Hits

/-! The high pair can be charged now or kept among the remaining pairs. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {α γ : Type*} {k d : ℕ}
variable (flag : γ → Bool)
def marked (u v : γ) (q : ℝ) := if flag u || flag v then q else 0

theorem passes_add (s r : ℕ) (x y : ℝ) :
    passes s r (x+y) = passes s r x + passes s r y := by
  unfold passes
  split <;> simp

theorem passes_sum {ι : Type*} (s r : ℕ) (A : Finset ι) (x : ι → ℝ) :
    passes s r (∑ i ∈ A, x i) = ∑ i ∈ A, passes s r (x i) := by
  unfold passes
  split <;> simp_all only [ite_true,ite_false,Finset.sum_const_zero]

theorem marked_nn (u v : γ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ marked flag u v q := by
  unfold marked
  split <;> positivity

theorem choose_now (s r : ℕ) (u v : γ) {q z : ℝ} (hq : 0 ≤ q) (hz : 0 ≤ z) :
    passes (s+1) ((flag u).toNat + (flag v).toNat + r) (q*z) ≤
      q * passes (s+1) r z + marked flag u v q * passes s r z := by
  cases a : flag u <;> cases b : flag v <;>
    simp only [passes,marked,a,b,Bool.toNat_true,Bool.toNat_false,Bool.true_or,
      Bool.false_or,if_true,Bool.false_eq_true,if_false] <;>
    split_ifs <;> first | omega | positivity | nlinarith [mul_nonneg hq hz]

#print axioms XuGap.SeaRoster.marked
#print axioms XuGap.SeaRoster.passes_add
#print axioms XuGap.SeaRoster.passes_sum
#print axioms XuGap.SeaRoster.marked_nn
#print axioms XuGap.SeaRoster.choose_now

end XuGap.SeaRoster
