import WeightTurn.Detected

/-! An even scalar functional of the weight-eight part. Its value is one on the free curvature witness and it is real under each reflection. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

def bar : ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun z := star z
  map_add' := star_add
  map_smul' x y := by simp [mul_comm]

def scalarOps : Ops ℂ where
  r _ := bar
  p := LinearMap.id
  rr _ z := star_star z
  pp _ := rfl
  rp _ _ := rfl
  comm _ _ _ _ := rfl

theorem face_even : lpar plaquette = plaquette := by
  rw [←LatticeCharacter.square,face_phase,face_phase]

theorem fixed_functional :
    ∃ b : Label →ₗ[ℂ] ℂ, b plaquette = 1 ∧
      (∀ a V, b (lrefl a V) = star (b V)) ∧ (∀ V, b (lpar V) = b V) ∧
      ∀ V, b (part 8 V) = b V := by
  obtain ⟨l,p,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem face_visible inferInstance
  change l plaquette ≠ 0 at p
  have init : ((l plaquette)⁻¹ • l) plaquette = 1 := inv_mul_cancel₀ p
  have initial : ∃ c : Label →ₗ[ℂ] ℂ, c plaquette = 1 ∧
      (∀ a V, c (lrefl a V) = star (c V)) ∧ ∀ V, c (lpar V) = c V := by
    refine exists_mean labelOps scalarOps (fun M => M plaquette = 1) ?_ ?_ _ init
    · intro M h
      change (1 / 2 : ℂ) * (M plaquette + M (lpar plaquette)) = 1
      rw [face_even,h]
      norm_num
    · intro a M h
      change (1 / 2 : ℂ) * (M plaquette + star (M (lrefl a plaquette))) = 1
      rw [face_reflect,h,star_one]
      norm_num
  obtain ⟨c,e,r,t⟩ := initial
  refine ⟨c.comp (part 8),?_,?_,?_,?_⟩
  · rw [LinearMap.comp_apply,show part 8 plaquette = plaquette from pure_eight,e]
  · intro a V
    rw [LinearMap.comp_apply,reflection_part,r];rfl
  · intro V
    rw [LinearMap.comp_apply,parity_part,t];rfl
  · intro V
    rw [LinearMap.comp_apply,part_part,if_pos rfl];rfl

end WeightTurn

#print axioms WeightTurn.face_even
#print axioms WeightTurn.fixed_functional
