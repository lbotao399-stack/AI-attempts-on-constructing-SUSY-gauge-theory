import ChargeLimit.CubeEquations
import ChargeLimit.CubeRank

/-! For each output chirality, use the six unscaled spin lifts in
the 1152 by 192 complex linear system of the article. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def system (c : Bool) : Coeff →ₗ[ℂ] (Pair → Coeff) where
  toFun C p := Y c p.val.1 p.val.2 * C - C * X p.val.1 p.val.2
  map_add' C D := by
    funext p
    simp only [Matrix.mul_add,Matrix.add_mul,Pi.add_apply]
    abel
  map_smul' z C := by
    funext p
    simp only [Matrix.mul_smul,Matrix.smul_mul,Pi.smul_apply,smul_sub,RingHom.id_apply]

lemma mem_system (c : Bool) (C : Coeff) :
    C ∈ LinearMap.ker (system c) ↔ Intertwines c C := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i j hij
    exact sub_eq_zero.mp (congrFun h ⟨(i,j),hij⟩)
  intro h
  funext p
  exact sub_eq_zero.mpr (h p.val.1 p.val.2 p.property)

def compress (c : Bool) : space c ≃ₗ[ℂ] LinearMap.ker (system c) where
  toFun A := ⟨pack c A.val,(mem_system _ _).mpr (Current.pack A.property)⟩
  invFun C := ⟨unpack c C.val,((mem_system _ _).mp C.property).unpack⟩
  left_inv A := Subtype.ext (Current.rows A.property).unpack_pack
  right_inv C := Subtype.ext (pack_unpack c C.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unknowns : Module.finrank ℂ Coeff = 192 := by
  rw [Module.finrank_matrix,size_output,size_input,Module.finrank_self]

theorem equations : Module.finrank ℂ (Pair → Coeff) = 1152 := by
  rw [Module.finrank_pi_fintype]
  simp only [unknowns,Finset.sum_const,Finset.card_univ,size_pairs]
  rfl

theorem nullity (c : Bool) : Module.finrank ℂ (LinearMap.ker (system c)) = 2 :=
  (compress c).finrank_eq.symm.trans (dimension c)

theorem rank (c : Bool) : Module.finrank ℂ (LinearMap.range (system c)) = 190 := by
  have h := (system c).finrank_range_add_finrank_ker
  rw [nullity,unknowns] at h
  omega

end ChargeLimit.Cube
