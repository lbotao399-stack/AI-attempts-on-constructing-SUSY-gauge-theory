import WeightTurn.Geometric
import WeightTurn.Block

/-! The weight action on Raw is the pullback of an actual operation on Smooth. No equations of motion and no replacement of the full curvature by its linear part enter. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

def weightMap (t : ℂ) : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => t ^ p.1.weight • FreeAlgebra.ι ℂ p

theorem on_letter (t : ℂ) (p : Factor) :
    weightMap t (FreeAlgebra.ι ℂ p) = t ^ p.1.weight • FreeAlgebra.ι ℂ p :=
  FreeAlgebra.lift_ι_apply _ _

theorem on_word (t : ℂ) (l : List Factor) :
    weightMap t (word l) = t ^ wordWeight l • word l := by
  induction l with
  | nil => simp [word_nil,wordWeight]
  | cons p l ih =>
    rw [word_cons,map_mul,on_letter,ih,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp [wordWeight,pow_add]

theorem actual_letter (t : ℝ) (Φ : Smooth) (p : Factor) :
    (t : ℂ)^p.1.weight • Φ.factor p = (field t Φ).factor p := by
  have h0 : ∀ v : Vec, pullVec t v 0 = v 0 := fun v => by simp [pullVec]
  obtain ⟨⟨ds,a,b⟩ | ⟨ds,i⟩,c⟩ := p
  · change _ • algebraMap ℂ _ (Φ.covs ds (Φ.curvature a b) 0 c) =
      algebraMap ℂ _ ((field t Φ).covs ds ((field t Φ).curvature a b) 0 c)
    rw [field_curv, covs_smul _ _ (pull_s t (curvature_smooth Φ _ _)),
      covs t Φ ds (curvature_smooth Φ _ _), Algebra.smul_def, ← map_mul]
    simp only [Pi.smul_apply,h0,smul_eq_mul,Letter.weight,pow_add,mul_assoc]
  · change _ • ExteriorAlgebra.ι ℂ (fun k => Φ.covs ds (Φ.ψ k i) 0 c) =
      ExteriorAlgebra.ι ℂ fun k => (field t Φ).covs ds ((field t Φ).ψ k i) 0 c
    rw [← map_smul]
    congr 1
    funext k
    change _ = (field t Φ).covs ds (fun x => (t:ℂ)^3 • pullVec t (Φ.ψ k i) x) 0 c
    rw [covs_smul _ _ (pull_s t (Φ.ψ_smooth k i)),covs t Φ ds (Φ.ψ_smooth k i)]
    simp only [Pi.smul_apply,h0,smul_eq_mul,Letter.weight,pow_add,mul_assoc]

theorem actual (t : ℝ) (Φ : Smooth) (P : Raw) :
    Φ.value (weightMap t P) = (field t Φ).value P := by
  induction P using FreeAlgebra.induction with
  | grade0 x => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | grade1 p =>
    rw [on_letter,map_smul]
    rw [show Φ.value (FreeAlgebra.ι ℂ p) = Φ.factor p from FreeAlgebra.lift_ι_apply _ _,
      show (field t Φ).value (FreeAlgebra.ι ℂ p) = (field t Φ).factor p from
        FreeAlgebra.lift_ι_apply _ _]
    exact actual_letter t Φ p
  | add _ _ a b => rw [map_add,map_add,a,b,map_add]
  | mul _ _ a b => rw [map_mul,map_mul,a,b,map_mul]

theorem dilation_zero (t : ℝ) {P : Raw} (h : P ∈ classicalZero) :
    weightMap t P ∈ classicalZero :=
  mem_zero.mpr fun Φ => by rw [actual,mem_zero.mp h]

end WeightTurn

#print axioms WeightTurn.on_letter
#print axioms WeightTurn.on_word
#print axioms WeightTurn.actual_letter
#print axioms WeightTurn.actual
#print axioms WeightTurn.dilation_zero
