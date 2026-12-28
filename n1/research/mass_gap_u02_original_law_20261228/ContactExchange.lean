import XuGap.ContactRecursion

/-!
# Moving the last contact through the original ordered labels
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} {I : Type*}

theorem appendedRows_decompose (B : Matrix (Fin (k+2)) I ℂ) :
    ∃ (C : Matrix (Fin k) I ℂ) (u w : I → ℂ), B = appendedRows C u w := by
  refine ⟨Matrix.of fun i => B (i.castAdd 2),B (Fin.natAdd k (0:Fin 2)),
    B (Fin.natAdd k (1:Fin 2)),?_⟩
  ext i j
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro a
    simp [appendedRows]
  intro a
  fin_cases a <;> simp [appendedRows]

def jointCoefficient (r : ActualU1FiniteRegulator)
    (B F : Matrix (Fin k) r.slots ℂ) : r.gaugeConfig → ℂ :=
  fun U => originalJoint r U B F

theorem jointCoefficient_perm (r : ActualU1FiniteRegulator)
    (B F : Matrix (Fin k) r.slots ℂ) (π : Perm (Fin k)) :
    jointCoefficient r (B.submatrix π id) (F.submatrix π id) =
      permutationWeight π • jointCoefficient r B F := by
  have hn := slotCount_pos r.geometry.n
  have he : jointRows (B.submatrix π id) (F.submatrix π id) =
      (jointRows B F).submatrix π id := rfl
  funext U
  simp only [jointCoefficient,originalJoint,jointWord,he,Pi.smul_apply,smul_eq_mul]
  rw [slotWord_permutation (jointOrder (slotOrder r.geometry.n)) (by omega),mul_left_comm]

theorem jointCoefficient_odd (r : ActualU1FiniteRegulator)
    (B F : Matrix (Fin k) r.slots ℂ) (h : Odd k) : jointCoefficient r B F = 0 := by
  have hn := slotCount_pos r.geometry.n
  obtain ⟨l,hl⟩ := h
  funext U
  rw [jointCoefficient,originalJoint,jointWord,slotWord_missing (jointOrder (slotOrder r.geometry.n))
    (by omega) _ _ (by omega),mul_zero,Pi.zero_apply]

theorem jointCoefficient_last (r : ActualU1FiniteRegulator)
    (B F : Matrix (Fin k) r.slots ℂ) (u w g f : r.slots → ℂ) :
    jointCoefficient r (appendedRows B u w) (appendedRows F g f) -
    jointCoefficient r (appendedRows B u w) (appendedRows F g 0) =
    -(g ⬝ᵥ (charge *ᵥ f)) • jointCoefficient r B F +
      ∑ j, (F j ⬝ᵥ (charge *ᵥ f)) • jointCoefficient r (B.updateRow j u) (F.updateRow j g) := by
  funext U
  simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    jointCoefficient]
  rw [originalJoint_last]
  ring

theorem exchange_update (F : Matrix (Fin k) I ℂ) (π : Perm (Fin k)) (i : Fin k) :
    (F.updateRow (π i) 0).submatrix π id = (F.submatrix π id).updateRow i 0 := by
  ext a j
  simp [submatrix_apply,updateRow_apply]

end XuGap

#print axioms XuGap.appendedRows_decompose
#print axioms XuGap.jointCoefficient_perm
#print axioms XuGap.jointCoefficient_odd
#print axioms XuGap.jointCoefficient_last
#print axioms XuGap.exchange_update
