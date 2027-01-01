import TargetReconstruction.FluxInputs.AlgebraGamma
import TargetReconstruction.FluxInputs.AlgebraLabels

namespace TargetReconstruction.Flux.Algebra
open Matrix Complex Paper
noncomputable section
set_option maxHeartbeats 400000

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def tensor (g : Fin 4 → Mat) (z y : ℂ) (μ r s : Fin 4) :=
  z • (g r * g s * g μ) + y • (g μ * g r * g s)

/-- Multiplication by the spin matrix transfers each of the three gamma factors. -/
theorem tensor_spin (A B : SL2) (z y : ℂ) (μ r s : Fin 4) :
    tensor (turned A B) z y μ r s * spin A B =
    spin A B * tensor diracGamma z y μ r s := by
  have h (a b c : Fin 4) :
      turned A B a * turned A B b * turned A B c * spin A B =
        spin A B * (diracGamma a * diracGamma b * diracGamma c) := by
    rw [Matrix.mul_assoc,gamma_spin,← Matrix.mul_assoc,Matrix.mul_assoc _ (turned A B b),
      gamma_spin,← Matrix.mul_assoc,gamma_spin]
    simp only [Matrix.mul_assoc]
  simp only [tensor,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,h]

/-- Expanding the two contracted strength indices gives a double sum. -/
theorem pair_expand (A B : SL2) (r s : Fin 4) :
    turned A B r * turned A B s =
    ∑ ρ, ∑ σ, (lor A B r ρ * lor A B s σ) • (diracGamma ρ * diracGamma σ) := by
  unfold turned
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]

/-- The vector and strength contractions give the tensor of the transformed gammas. -/
theorem tensor_expand (A B : SL2) (z y : ℂ) (μ r s : Fin 4) :
    tensor (turned A B) z y μ r s =
    ∑ ν, ∑ ρ, ∑ σ, (lor A B μ ν * (lor A B r ρ * lor A B s σ)) •
      tensor diracGamma z y ν ρ σ := by
  unfold tensor
  rw [Matrix.mul_assoc (turned A B μ),pair_expand]
  unfold turned
  rw [Matrix.mul_sum,Matrix.sum_mul (s := Finset.univ) (f := fun ν => lor A B μ ν • diracGamma ν)]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  simp only [smul_smul,mul_comm,mul_assoc]

/-- At a strength label the coefficients of the current are the entries of its tensor. -/
theorem current_entry (z y : ℂ) (μ a r s b : Fin 4) :
    current z y μ a (.strength r s b) = tensor diracGamma z y μ r s a b := by
  simp [current,unit,Finset.sum_apply,Pi.single_apply,tensor,ite_and]

/-- The upper rows of the spin matrix act by the inverse of the first factor. -/
theorem upper (A B : SL2) (M : Mat) (α : Fin 2) (b : Fin 4) :
    (spin A B * M) (Fin.castAdd 2 α) b =
    ∑ β, (A⁻¹).val α β * M (Fin.castAdd 2 β) b := by
  rw [Matrix.mul_apply,← (finSumFinEquiv (m := 2) (n := 2)).sum_comp,Fintype.sum_sum_type]
  simp only [spin,blocks,reindex_apply,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.symm_apply_apply]
  change (∑ β, (A⁻¹).val α β * M (Fin.castAdd 2 β) b) +
    (∑ β : Fin 2, (0 : ℂ) * M (Fin.natAdd 2 β) b) = _
  simp

/-- The target action on a strength component contracts all three indices. -/
theorem rotate_entry (A B : SL2) (z y : ℂ) (ν a r s b : Fin 4) :
    targetOps.rot (A,B) (current z y ν a) (.strength r s b) =
    ∑ ρ, ∑ σ, (lor A B r ρ * lor A B s σ) *
      (tensor diracGamma z y ν ρ σ * spin A B) a b := by
  change ∑ l, current z y ν a l * coeff A B l (.strength r s b) = _
  rw [field_sum]
  simp only [coeff,mul_zero,Finset.sum_const_zero,zero_add,current_entry,Matrix.mul_apply,
    Finset.mul_sum,mul_left_comm]

/-- The rotated current contracted with a Lorentz row turns only on its spin index. -/
theorem current_rot {o : Ops (Field → ℂ)} (h : ForTarget o) (A B : SL2) (z y : ℂ)
    (μ : Fin 4) (α : Fin 2) :
    ∑ ν, lor A B μ ν • o.rot (A,B) (current z y ν (Fin.castAdd 2 α)) =
    ∑ β, (A⁻¹).val α β • current z y μ (Fin.castAdd 2 β) := by
  rw [rot_target h]
  funext l
  cases l with
  | bilinear u =>
    have e (ν a : Fin 4) : targetOps.rot (A,B) (current z y ν a) (.bilinear u) = 0 := by
      change ∑ l, current z y ν a l * coeff A B l (.bilinear u) = 0
      rw [field_sum]
      simp [coeff,current,unit,Finset.sum_apply]
    simp only [Finset.sum_apply,Pi.smul_apply,e,smul_zero,Finset.sum_const_zero]
    simp [current,unit,Finset.sum_apply]
  | strength r s b =>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rotate_entry,current_entry]
    rw [← upper A B,← tensor_spin,tensor_expand]
    simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def J (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (α : Fin 2) (μ : Fin 4) :=
  j (current z y μ (Fin.castAdd 2 α))

/-- The renormalized current obeys the same transformation law. -/
theorem current_map (h : TargetLabels o o' j) (A B : SL2) (z y : ℂ)
    (μ : Fin 4) (α : Fin 2) :
    ∑ ν, lor A B μ ν • o.rot (A,B) (J j z y α ν) =
    ∑ β, (A⁻¹).val α β • J j z y β μ := by
  simpa only [J,map_sum,map_smul,h.rot] using congrArg j (current_rot h.target A B z y μ α)

end
end TargetReconstruction.Flux.Algebra
