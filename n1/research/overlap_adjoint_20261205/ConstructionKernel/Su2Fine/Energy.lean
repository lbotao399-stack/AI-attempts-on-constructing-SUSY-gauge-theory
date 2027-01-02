import Su2Fine.Transfer

/-! Real quadratic forms in the original counting norm. The rectangular case is used for the physical average and for the internal edges. -/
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

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem column_energy (A : Matrix I J ℂ) (v : Test J) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = (↑(len (A *ᵥ v)^2):ℂ) := by
  rw [← Joint.row_energy,dotProduct_comm (A *ᵥ v),Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

theorem column_length [DecidableEq J] (A : Matrix I J ℂ) (h : Aᴴ * A = 1) (v : Test J) :
    len (A *ᵥ v) = len v := by
  have he := column_energy A v
  rw [h,Matrix.one_mulVec,dotProduct_comm,Joint.row_energy,Complex.ofReal_inj] at he
  exact (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp he.symm

theorem column_bound [DecidableEq J] (A : Matrix I J ℂ) (v : Test J) :
    len (A *ᵥ v) ≤ ‖A‖ * len v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv J ℂ).symm v)

theorem column_triangle (v w : Test I) : len (v+w) ≤ len v + len w :=
  norm_add_le ((EuclideanSpace.equiv I ℂ).symm v) ((EuclideanSpace.equiv I ℂ).symm w)

def form (A : Matrix I I ℂ) (v : Test I) : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re

theorem form_add (A B : Matrix I I ℂ) (v : Test I) :
    form (A+B) v = form A v + form B v := by
  rw [form,Matrix.add_mulVec,dotProduct_add,Complex.add_re]
  rfl

theorem form_sub (A B : Matrix I I ℂ) (v : Test I) :
    form (A-B) v = form A v - form B v := by
  rw [form,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]
  rfl

theorem form_scale (s : ℝ) (A : Matrix I I ℂ) (v : Test I) :
    form ((s:ℂ) • A) v = s * form A v := by
  rw [form,Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem form_gram (A : Matrix I J ℂ) (v : Test J) :
    form (Aᴴ * A) v = len (A *ᵥ v)^2 := by
  rw [form,column_energy,Complex.ofReal_re]

theorem form_one [DecidableEq I] (v : Test I) :
    form (1 : Matrix I I ℂ) v = len v ^ 2 := by
  rw [form,Matrix.one_mulVec,dotProduct_comm,Joint.row_energy,Complex.ofReal_re]

theorem form_adjoint (A : Matrix I I ℂ) (v : Test I) : form (star A) v = form A v := by
  have he : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (Aᴴ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec _ Aᴴ,← Matrix.star_mulVec,dotProduct,star_sum,dotProduct]
    simp only [star_mul,Pi.star_apply,star_star]
  exact (congrArg Complex.re he).symm

theorem form_upper (A : Matrix I I ℂ) (v : Test I) : form A v ≤ len v * len (A *ᵥ v) := by
  apply (Complex.re_le_norm _).trans
  rw [dotProduct_comm]
  have h := norm_inner_le_norm (𝕜:=ℂ) ((EuclideanSpace.equiv I ℂ).symm v)
    ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ v))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  exact h

end XuGap.Su2Construction.Fine
end
