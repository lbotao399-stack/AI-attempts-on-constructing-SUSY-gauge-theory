import Su2Block.Entries

/-! The physical dilation sends the transported arithmetic mean at spacing a to the dimensionless field at spacing 3a. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def mean (U : Config (n*3)) : Matrix (Slot n) (Slot (n*3)) ℂ :=
  ((Real.sqrt 3:ℝ):ℂ)⁻¹ • average U

theorem mean_coeff : ((Real.sqrt 3:ℝ):ℂ)⁻¹ * (1/9:ℂ) =
    3 * ((Real.sqrt 3:ℝ):ℂ) / 81 := by
  have hs : ((Real.sqrt 3:ℝ):ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  field_simp
  linear_combination -27 * hs

theorem mean_cell (U : Config (n*3)) (x : Site n) (u : Site 3)
    (s : Fin 4) (i j : Fin 3) (a : ℝ) :
    ((a * Real.sqrt a : ℝ):ℂ) * mean U (x,s,i) (cells n (x,u),s,j) =
      (((3*a)*Real.sqrt (3*a) : ℝ):ℂ) / 81 * (adjColor (tree U x u) i j : ℂ) := by
  rw [mean,Matrix.smul_apply,smul_eq_mul,average_cell,if_pos ⟨rfl,rfl⟩,← mul_assoc
    ((Real.sqrt 3:ℝ):ℂ)⁻¹,mean_coeff,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  push_cast
  ring

theorem mean_contact (U : Config (n*3)) :
    mean U * (charge (n:=n*3))⁻¹ * (mean U)ᵀ =
      (1/3:ℂ) • (charge (n:=n))⁻¹ := by
  rw [mean,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    average_charge,smul_smul,← sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem scales (r : FixedRegulator) :
    (fineRegulator r).geometry.n = r.geometry.n * 3 ∧
    (fineRegulator r).spacing * 3 = r.spacing ∧ (fineRegulator r).beta = r.beta ∧
    ((fineRegulator r).geometry.n:ℝ) * (fineRegulator r).spacing =
      (r.geometry.n:ℝ) * r.spacing := by
  refine ⟨rfl,div_mul_cancel₀ _ (by norm_num),rfl,?_⟩
  change ((r.geometry.n * 3 : ℕ):ℝ) * (r.spacing/3) = _
  push_cast
  ring

end XuGap.Su2Construction.Block
end
