import Su2Fine.Gradient
import Su2Joint.Reverse

/-! The actual plus Gaussian contributes the orthogonal averaging projection to the full fine matrix. Its real part is a sum of three squared lengths. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n]

def lifted (U : Config (n*3)) (m : ℝ) : ActualFiniteSU2OverlapU01.Op (n*3) :=
  massive U m + (average U)ᴴ * average U

theorem lifted_precision (U : Config (n*3)) (m : ℝ) :
    charge * lifted U m = majoranaMatrix U m +
      (3:ℂ) • ((mean U)ᵀ * charge * mean U) := by
  rw [lifted,mul_add,majoranaMatrix,Matrix.mul_assoc (mean U)ᵀ,← Joint.mean_spin,
    ← Matrix.mul_assoc (mean U)ᵀ,Joint.backwards_square,Matrix.smul_mul,smul_smul,
    show (3:ℂ) * (1/3) = 1 by norm_num,one_smul,Joint.projection_charge,
    Joint.projection,average_transpose]

theorem overlap_square {β : ℝ} {U : Config n}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    (2:ℂ) • (star (overlap U) * overlap U) = overlap U + star (overlap U) := by
  have hu := bg_unitary_factor β U (as_background h)
  rw [overlap,star_smul,star_add,star_one,show star (1/2:ℂ) = (1/2:ℂ) by norm_num,
    smul_mul_assoc,mul_smul_comm,add_mul,mul_add (star _),hu,mul_one,one_mul]
  module

theorem overlap_form {β : ℝ} {U : Config n}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (v : Test (Slot n)) :
    form (overlap U) v = len (overlap U *ᵥ v)^2 := by
  have he := congrArg (fun A => form A v) (overlap_square h)
  dsimp only at he
  rw [form_add,form_adjoint,← Complex.ofReal_ofNat,form_scale,
    Matrix.star_eq_conjTranspose,form_gram] at he
  linarith

theorem residual_form {β : ℝ} {U : Config n}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (v : Test (Slot n)) :
    len ((1-overlap U) *ᵥ v)^2 = len v^2 - len (overlap U *ᵥ v)^2 := by
  rw [← form_gram,← Matrix.star_eq_conjTranspose,star_sub,star_one,sub_mul,mul_sub (star _),
    one_mul,mul_one,form_sub,form_sub,form_sub,form_one,
    form_adjoint,Matrix.star_eq_conjTranspose,form_gram,overlap_form h]
  ring

theorem lifted_form {β : ℝ} {U : Config (n*3)}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) (v : Test (Slot (n*3))) :
    form (lifted U m) v = len (overlap U *ᵥ v)^2 + m * len ((1-overlap U) *ᵥ v)^2 +
      len (average U *ᵥ v)^2 := by
  rw [lifted,massive,form_add,form_gram,form_add,form_scale,form_scale,form_one,
    overlap_form h,residual_form h]
  ring

end XuGap.Su2Construction.Fine
end
