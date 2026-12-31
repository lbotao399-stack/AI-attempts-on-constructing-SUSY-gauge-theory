import SeaFour.Wick

/-! A rank-two alternating form has zero four-slot Pfaffian. The cancellation is over all matchings. -/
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
variable {ι : Type*} (M : ι → ι → ℂ)

def bracket (f g h k : ι) := M f g * M h k - M f h * M g k + M f k * M g h

variable (skew : ∀ i j, M i j = -M j i)
  (decomp : ∃ a b s t : ι → ℂ, ∀ i j, M i j = a i * s j + b i * t j)

include decomp in
theorem minor_zero (f g h k : ι) :
    M f f * (M g g * M h k - M g k * M h g) -
    M f g * (M g f * M h k - M g k * M h f) +
    M f k * (M g f * M h g - M g g * M h f) = 0 := by
  obtain ⟨a,b,s,t,v⟩ := decomp
  simp only [v]
  ring

include skew decomp

theorem pivot (f g h k : ι) : M f g * bracket M f g h k = 0 := by
  have z (i : ι) : M i i = 0 := by
    have e : 2 * M i i = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (skew i i)
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  have e := minor_zero M decomp f g h k
  rw [z f,z g,skew g f,skew h g,skew h f] at e
  unfold bracket
  linear_combination e

theorem cancellation (f g h k : ι) : bracket M f g h k = 0 := by
  by_cases p : M f g = 0
  · by_cases r : M f h = 0
    · by_cases s : M g h = 0
      · simp [bracket,p,r,s]
      have e := (mul_eq_zero.mp (pivot M skew decomp g h f k)).resolve_left s
      rw [bracket,skew g f,skew h f] at e
      unfold bracket
      linear_combination e
    have e := (mul_eq_zero.mp (pivot M skew decomp f h g k)).resolve_left r
    rw [bracket,skew h g] at e
    unfold bracket
    linear_combination -e
  exact (mul_eq_zero.mp (pivot M skew decomp f g h k)).resolve_left p

#print axioms XuGap.SeaFour.bracket
#print axioms XuGap.SeaFour.minor_zero
#print axioms XuGap.SeaFour.pivot
#print axioms XuGap.SeaFour.cancellation

end XuGap.SeaFour
