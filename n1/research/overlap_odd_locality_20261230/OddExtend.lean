import OddWeak
import OddPair
import OddUnit

/-!
# Testing an anticommutator on compact truncations of either argument
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance

theorem extend_right (d : Data T) (V W : T.L) (f g : Test)
    (h : ∀ g' : Test, HasCompactSupport g' → tsupport g' ⊆ tsupport g → pair T V W f g' = 0) :
    pair T V W f g = 0 := by
  obtain ⟨χ,k,c⟩ := unit_cut
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  rw [LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
  obtain ⟨A,e,l⟩ := weak_cut d W χ g c (T.field (T.star V) (Deriv.cj f) w) v
  obtain ⟨B,b,r⟩ := weak_cut d W χ g c w (T.field V f v)
  apply vanish _ (add_nonneg e b)
  intro a ha up
  have m : right T V W f (cut χ g a ha) = 0 := h _ (cut_compact χ g a ha k) (cut_support χ g a ha)
  have eq : pair T V W f (g - cut χ g a ha) = pair T V W f g := by
    change right T V W f (g - cut χ g a ha) = right T V W f g
    rw [map_sub,m,sub_zero]
  rw [← eq,mul_add]
  simp only [pair, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, inner_add_right,
    d.field_star V f _ (Deriv.cj_apply f)]
  exact (norm_add_le _ _).trans (add_le_add (l a ha up) (r a ha up))

#print axioms OddLocal.extend_right
end OddLocal
