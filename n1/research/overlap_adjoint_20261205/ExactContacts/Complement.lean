import ExactContacts.LabelMetric

/-! # The intrinsic projection onto a finite-dimensional space of labels -/

noncomputable section
open LatticeGap
namespace ExactContacts

variable (L : Submodule ℂ Label)

def labelRead : L →ₛₗ[starRingEnd ℂ] Module.Dual ℂ L where
  toFun V := (labelForm V.val).domRestrict L
  map_add' V W := by ext U; simp [LinearMap.domRestrict_apply]
  map_smul' c V := by ext U; simp [LinearMap.domRestrict_apply]

variable [FiniteDimensional ℂ L]

theorem label_onto : Function.Surjective (labelRead L) := by
  apply LinearMap.range_eq_top.mp
  have h : (LinearMap.range (labelRead L)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro V u
    have e := (Submodule.mem_dualCoannihilator V).mp u (labelRead L V) ⟨V,rfl⟩
    exact Subtype.ext (label_definite e)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (labelRead L)),
    h,Submodule.dualAnnihilator_bot]

def partIn (V : Label) : Label := (label_onto L ((labelForm V).domRestrict L)).choose.val

theorem part_in (V : Label) : partIn L V ∈ L :=
  (label_onto L ((labelForm V).domRestrict L)).choose.property

theorem part_form (V : Label) {U : Label} (h : U ∈ L) :
    labelForm (partIn L V) U = labelForm V U :=
  LinearMap.congr_fun (label_onto L ((labelForm V).domRestrict L)).choose_spec ⟨U,h⟩

theorem part_unique {V W : Label} (w : W ∈ L)
    (a : ∀ U ∈ L, labelForm V U = labelForm W U) : partIn L V = W := by
  have h := sub_mem (part_in L V) w
  apply sub_eq_zero.mp
  apply label_definite
  rw [map_sub labelForm,LinearMap.sub_apply,part_form L V h,a _ h,sub_self]

def proj : Module.End ℂ Label where
  toFun := partIn L
  map_add' V W := by
    refine part_unique L (add_mem (part_in L V) (part_in L W)) fun U h => ?_
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,part_form L _ h,part_form L _ h]
  map_smul' c V := by
    refine part_unique L (L.smul_mem c (part_in L V)) fun U h => ?_
    rw [map_smulₛₗ,map_smulₛₗ,LinearMap.smul_apply,LinearMap.smul_apply,part_form L _ h]
    rfl

theorem proj_fixes {V : Label} (h : V ∈ L) : proj L V = V :=
  part_unique L h (fun _ _ => rfl)

theorem proj_zero {V : Label} (e : ∀ W ∈ L, labelForm V W = 0) : proj L V = 0 :=
  part_unique L (zero_mem _) fun W h => by rw [e _ h,map_zero]; rfl

end ExactContacts
