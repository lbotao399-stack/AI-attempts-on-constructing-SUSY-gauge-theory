import TargetReconstruction.ChargeAlgebra.Nodes
import Paper.TargetTests

namespace TargetReconstruction.MomentumTurn
open Matrix Complex Paper
open scoped ComplexConjugate
noncomputable section

/-- On two by two matrices the adjugate is linear. -/
private def adj : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := adjugate
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' z X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

/-- The adjugate removes the metric sign from a Pauli matrix. -/
private lemma adj_sigma (μ : Fin 4) : adj ((metric μ : ℂ) • sigma μ) = sigma μ := by
  rw [map_smul]
  change (metric μ : ℂ) • adjugate (sigma μ) = sigma μ
  fin_cases μ
  · change ((-1 : ℝ) : ℂ) • adjugate !![(0:ℂ),1;1,0] = !![0,1;1,0]
    rw [adjugate_fin_two_of]
    simp
  · change ((-1 : ℝ) : ℂ) • adjugate !![0,-I;I,0] = !![0,-I;I,0]
    rw [adjugate_fin_two_of]
    simp
  · change ((-1 : ℝ) : ℂ) • adjugate !![(1:ℂ),0;0,-1] = !![1,0;0,-1]
    rw [adjugate_fin_two_of]
    simp
  · change ((1 : ℝ) : ℂ) • adjugate (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [adjugate_one, ofReal_one, one_smul]

/-- Taking the conjugate transpose transposes the Lorentz matrix. -/
private lemma transpose_action (A : SL2) (ν : Fin 4) :
    A.valᴴ * sigma ν * A.val =
      ∑ μ, ((metric μ * metric ν * lorentz A ν μ : ℝ) : ℂ) • sigma μ := by
  let B : SL2 := ⟨A.valᴴ, by rw [det_conjTranspose, A.prop, star_one]⟩
  have h (μ : Fin 4) : lorentz B μ ν = lorentz A ν μ := by
    have t : trace (sigma μ * A.valᴴ * sigma ν * A.val) =
        trace (sigma ν * A.val * sigma μ * A.valᴴ) := by
      rw [Matrix.mul_assoc (sigma μ * A.valᴴ), Matrix.mul_assoc (sigma ν * A.val),
        trace_mul_comm]
    simp only [lorentz, of_apply, B, conjTranspose_conjTranspose, t, mul_comm (metric μ)]
  simpa only [h, show B.val = A.valᴴ from rfl, conjTranspose_conjTranspose] using
    sigma_transform B ν

/-- A row of the Lorentz matrix acts on sigma by the inverse spinor transformation. -/
lemma sigma_row (A : SL2) (ν : Fin 4) :
    ∑ μ, (lorentz A ν μ : ℂ) • sigma μ = (A⁻¹).val * sigma ν * (A⁻¹).valᴴ := by
  calc
    _ = adj ((metric ν : ℂ) • (A.valᴴ * sigma ν * A.val)) := by
      rw [transpose_action, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have e : (metric ν : ℂ) * ↑(metric μ * metric ν * lorentz A ν μ) =
          (lorentz A ν μ : ℂ) * metric μ := by
        push_cast
        unfold metric
        split_ifs <;> simp
      rw [smul_smul, e, mul_smul, map_smul, adj_sigma]
    _ = _ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      change adjugate _ = _
      rw [adjugate_mul_distrib, adjugate_mul_distrib, ← adjugate_conjTranspose,
        show adjugate ((metric ν : ℂ) • sigma ν) = sigma ν from adj_sigma ν,
        show (A⁻¹).val = adjugate A.val from Matrix.SpecialLinearGroup.coe_inv A,
        Matrix.mul_assoc]

end
end TargetReconstruction.MomentumTurn
