import XuGap.CommonDiagonal
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Algebraic extension in every label slot

The iteration property is stable under finite linear combinations.
In particular complex label coefficients do not enter any diagonal
count and we do not have to take a common tail for all labels.
-/

noncomputable section
open Filter Topology Function
namespace XuGap.CommonOS

variable {L A : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup A] [Module ℂ A] {k : ℕ}

structure LinearSlots (F : (Fin k → L) → A) : Prop where
  add : ∀ V i a b, F (update V i (a+b)) = F (update V i a) + F (update V i b)
  scale : ∀ V i (c : ℂ) a, F (update V i (c • a)) = c • F (update V i a)

structure Stable (P : A → Prop) : Prop where
  zero : P 0
  add : ∀ a b, P a → P b → P (a+b)
  scale : ∀ (c : ℂ) a, P a → P (c • a)

theorem by_labels {F : (Fin k → L) → A} (h : LinearSlots F) {P : A → Prop}
    (hp : Stable P) {B : Set L} (hb : Submodule.span ℂ B = ⊤)
    (ht : ∀ W : Fin k → B, P (F fun i => (W i).val)) : ∀ V, P (F V) := by
  classical
  suffices e : ∀ S : Finset (Fin k), ∀ V, (∀ i ∉ S, V i ∈ B) → P (F V) by
    exact fun V => e Finset.univ V (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro V hV
    exact ht (fun i => ⟨V i,hV i (by simp)⟩)
  | @insert i S _ ih =>
    intro V hV
    have hi : V i ∈ Submodule.span ℂ B := by rw [hb]; exact Submodule.mem_top
    have hm : P (F (update V i (V i))) := by
      refine Submodule.span_induction (p := fun x _ => P (F (update V i x))) ?_ ?_ ?_ ?_ hi
      · intro x hx
        apply ih
        intro j hj
        by_cases he : j = i
        · subst j
          rwa [update_self]
        · rw [update_of_ne he]
          exact hV _ (by simp [he,hj])
      · have hz := h.scale V i 0 0
        rw [zero_smul,zero_smul] at hz
        change P (F (update V i 0))
        rw [hz]
        exact hp.zero
      · intro x y _ _ hx hy
        rw [h.add]
        exact hp.add _ _ hx hy
      · intro c x _ hx
        rw [h.scale]
        exact hp.scale c _ hx
    simpa only [update_eq_self] using hm

theorem settles_stable : Stable Settles := by
  constructor
  · exact ⟨0,tendsto_const_nhds⟩
  · rintro a b ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨_,hz.add hw⟩
  · rintro c a ⟨z,hz⟩
    exact ⟨_,(tendsto_const_nhds (x := c)).smul hz⟩

def Iterates (X : ℕ → ℕ → ℂ) : Prop :=
  ∃ g : ℕ → ℂ, (∀ᶠ i in atTop, Tendsto (X i) atTop (𝓝 (g i))) ∧ Settles g

theorem iterates_stable : Stable Iterates := by
  constructor
  · exact ⟨0,Eventually.of_forall fun _ => tendsto_const_nhds,settles_stable.zero⟩
  · rintro a b ⟨f,hf,h⟩ ⟨g,hg,j⟩
    refine ⟨f+g,?_,settles_stable.add _ _ h j⟩
    filter_upwards [hf,hg] with i hi hj
    exact hi.add hj
  · rintro c a ⟨f,hf,h⟩
    refine ⟨c • f,?_,settles_stable.scale c _ h⟩
    filter_upwards [hf] with i hi
    exact (tendsto_const_nhds (x := c)).smul hi

#print axioms XuGap.CommonOS.LinearSlots
#print axioms XuGap.CommonOS.Stable
#print axioms XuGap.CommonOS.by_labels
#print axioms XuGap.CommonOS.settles_stable
#print axioms XuGap.CommonOS.Iterates
#print axioms XuGap.CommonOS.iterates_stable

end XuGap.CommonOS
