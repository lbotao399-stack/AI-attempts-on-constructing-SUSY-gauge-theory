import SeaFour.Rule

/-! Which constant multipliers preserve the compulsory rank-two cancellation? -/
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
abbrev Point := ℂ × ℂ

def wedge2 (u v : Point) := u.1 * v.2 - u.2 * v.1

def leading (a b c : ℂ) (u v w z : Point) :=
  a * wedge2 u v * wedge2 w z - b * wedge2 u w * wedge2 v z + c * wedge2 u z * wedge2 v w

theorem mask_criterion (a b c : ℂ) :
    (∀ u v w z, leading a b c u v w z = 0) ↔ a = b ∧ b = c := by
  constructor
  · intro h
    have e := h (1,0) (0,1) (0,1) (1,0)
    have f := h (1,0) (1,0) (0,1) (0,1)
    simp only [leading,wedge2] at e f
    exact ⟨by linear_combination -e,by linear_combination -f⟩
  rintro ⟨rfl,rfl⟩ u v w z
  unfold leading wedge2
  ring

theorem singular_mask {a b c : ℂ} (bad : ¬(a = b ∧ b = c)) :
    ∃ u v w z : Point, ∀ B : ℝ, ∃ m ∈ Set.Ioc (0:ℝ) 1,
      B < ‖leading a b c u v w z / (m:ℂ)‖ := by
  have h := mt (mask_criterion a b c).mp bad
  push_neg at h
  obtain ⟨u,v,w,z,n⟩ := h
  refine ⟨u,v,w,z,fun B => ?_⟩
  let A := ‖leading a b c u v w z‖
  have p : 0 < A := norm_pos_iff.mpr n
  have d := abs_nonneg B
  have j : 0 < |B|+1 := by positivity
  let m := min 1 (A / (|B|+1))
  have x : 0 < m := lt_min one_pos (div_pos p j)
  refine ⟨m,⟨x,min_le_left _ _⟩,?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg x.le,lt_div_iff₀ x]
  have e : m * (|B|+1) ≤ A := (le_div_iff₀ j).mp (min_le_right _ _)
  change B * m < A
  nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self B) x.le,x,e]

#print axioms XuGap.SeaFour.Point
#print axioms XuGap.SeaFour.wedge2
#print axioms XuGap.SeaFour.leading
#print axioms XuGap.SeaFour.mask_criterion
#print axioms XuGap.SeaFour.singular_mask

end XuGap.SeaFour
