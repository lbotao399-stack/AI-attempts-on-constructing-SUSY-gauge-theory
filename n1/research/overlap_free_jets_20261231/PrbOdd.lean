import PrbBase

/-!
# One finite exterior space suffices for the odd part of a fixed element
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

theorem odd_support (x : Sup U W) :
    ∃ S : Submodule ℂ W, FiniteDimensional ℂ S ∧
      ∀ h : Module.End ℂ W, (∀ w ∈ S, h w = w) → sub .id h x = x := by
  induction x using FreeModel.ind with
  | c r => exact ⟨⊥,inferInstance,fun _ _ => AlgHom.commutes _ _⟩
  | e u =>
    refine ⟨⊥,inferInstance,fun _ _ => ?_⟩
    simp only [sub,lift_ev,LinearMap.comp_apply,LinearMap.id_apply]
  | o w =>
    refine ⟨Submodule.span ℂ {w},inferInstance,fun h hh => ?_⟩
    simp only [sub,lift_od,LinearMap.comp_apply,hh w (Submodule.subset_span (Set.mem_singleton w))]
  | m x y hx hy =>
    obtain ⟨S,hS,a⟩ := hx
    obtain ⟨T,hT,b⟩ := hy
    refine ⟨S ⊔ T,inferInstance,fun h hh => ?_⟩
    rw [map_mul,a h (fun w hw => hh w (Submodule.mem_sup_left hw)),
      b h (fun w hw => hh w (Submodule.mem_sup_right hw))]
  | a x y hx hy =>
    obtain ⟨S,hS,a⟩ := hx
    obtain ⟨T,hT,b⟩ := hy
    refine ⟨S ⊔ T,inferInstance,fun h hh => ?_⟩
    rw [map_add,a h (fun w hw => hh w (Submodule.mem_sup_left hw)),
      b h (fun w hw => hh w (Submodule.mem_sup_right hw))]

theorem finite_odd (x : Sup U W) :
    ∃ (m : ℕ) (g : W →ₗ[ℂ] Fin m → ℂ) (h : (Fin m → ℂ) →ₗ[ℂ] W),
      ∀ f : Module.Dual ℂ U, recoverOdd h (superRead f g x) = scalarSub f x := by
  obtain ⟨S,fS,hS⟩ := odd_support x
  let b := (finBasis ℂ S).equivFun
  obtain ⟨g,hg⟩ := b.toLinearMap.exists_extend
  let h := S.subtype.comp b.symm.toLinearMap
  have a : sub .id (h.comp g) x = x := by
    refine hS _ ?_
    intro w hw
    have e : g w = b ⟨w,hw⟩ := DFunLike.congr_fun hg ⟨w,hw⟩
    simp only [LinearMap.comp_apply,h,e,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply]
  refine ⟨_,g,h,fun f => ?_⟩
  rw [sub_read,a]

#print axioms LinearJets.odd_support
#print axioms LinearJets.finite_odd
end LinearJets
