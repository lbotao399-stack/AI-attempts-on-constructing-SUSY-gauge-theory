import ChargeLimit.GapAction
import ChargeLimit.GapInduction

/-! Passing from pairs of individual words to finite sums.
The short-word subspaces and the one-plane subspace are distinct.
Membership in the latter does not impose a bound on length. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Gaps
open Complex Flux
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {t r : ℝ}
variable {q : Action D} {χ : Fin 3} {x y : D} {i : Fin 2} {L : Submodule ℂ D}
variable {F : Family} {m n k : ℕ} {j : Slot n} {u : Points n} {f : Points n → ℂ}

lemma span_pair (B : Entries D) (A C : D →ₗ[ℂ] D) {U : Set D}
    (h : ∀ x ∈ U, ∀ y ∈ U, B x (A y) = B (C x) y)
    (hx : x ∈ Submodule.span ℂ U) (hy : y ∈ Submodule.span ℂ U) :
    B x (A y) = B (C x) y := by
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy => exact h x hx y hy
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hi hj =>
    simp only [map_add,LinearMap.add_apply,hi,hj]
  | add_right _ _ _ _ _ _ hi hj =>
    simp only [map_add,hi,hj]
  | smul_left c _ _ _ _ hi =>
    simp only [map_smulₛₗ,LinearMap.smul_apply,RingHom.id_apply,hi]
  | smul_right c _ _ _ _ hi =>
    simp only [map_smul,hi]

theorem mates_span (w : ShiftLaw G S) {U : Set D}
    (h : ∀ t, 0 < t → ∀ i, ∀ x ∈ U, ∀ y ∈ U,
      G x (S t 0 (q.left i y)) = G (q.right i x) (S t 0 y)) :
    MatesOn G S q (Submodule.span ℂ U) := by
  intro t ht i x hx y hy
  have e := h t ht i
  simp only [← w.translated_apply ht] at e ⊢
  exact span_pair _ (q.left i) (q.right i) e hx hy

structure Legs (D : Type) where
  length : ℕ → Set D
  plane : Set D

namespace Legs
variable (W : Legs D)

def short (m : ℕ) := Submodule.span ℂ {x | ∃ n, n ≤ m ∧ x ∈ W.length n}
def thin := Submodule.span ℂ W.plane

lemma monotone : Monotone W.short :=
  fun _ _ h => Submodule.span_mono fun _ ⟨k,hk,hx⟩ => ⟨k,hk.trans h,hx⟩

structure Grading (q : Action D) (χ : Fin 3) : Prop where
  plane : Preserves q χ W.thin
  levels : ∀ m, Preserves q χ (W.short m)
  span : Submodule.span ℂ (⋃ n, W.length n) = ⊤

end Legs
end ChargeLimit.Heat.Gaps
