import LoCircle
import LoOrigin

/-!
# Consequences of the one-plane word laws for the full spin cover
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzRaw

theorem odd : OddClaim := by
  intro T W K P m f h k E e w i o
  obtain ⟨c,_,g,a,b⟩ := circles m f h w i
  rw [shift k _ e _ _ a]
  exact (word k E e _ (LorentzReflect.extension b)).2.1 (odd_period m (g 0) o)

theorem group : RawGroup := by
  intro T W K P m f h k
  let S := {w | Small P w}
  let v := fun w : S => P.val w
  have d : Dense ((Submodule.span ℂ (range v)) : Set T.H) := by
    change Dense ((Submodule.span ℂ (range fun w : S => P.val w)) : Set T.H)
    rw [← image_eq_range]
    exact h
  have a (w : S) : ∃ c : ℝ, 0 < c ∧ (∀ t, Positive P (circle P w c t)) ∧
      Recenter T K (P.val w) (P.val (circle P w c 0)) ∧
      LorentzReflect.ReflectPatch T K (fun t => P.val (circle P w c t)) :=
    circles m f h _ w.property.1
  choose c cp cg u r using a
  exact LorentzReflect.group (v := v) (F := fun w t => P.val (circle P w (c w) t))
    k d (fun w => ⟨u w,r w⟩)

#print axioms LorentzRaw.odd
#print axioms LorentzRaw.group
end LorentzRaw
