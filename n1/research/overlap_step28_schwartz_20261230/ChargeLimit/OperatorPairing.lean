import ChargeLimit.WordReturn
import ChargeLimit.ShiftPairing
import ChargeLimit.ClosedPair

/-! Recover the unshifted pairing and descent through the
Gram radical directly from the positive-time adjoint relation. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}

def Paired (G : Entries D) (S : ℝ → Three → D → D) (A B : D →ₗ[ℂ] D) :=
  ∀ t, 0 < t → ∀ x y, G x (S t 0 (A y)) = G (B x) (S t 0 y)

def Regularized (G : Entries D) (S : ℝ → Three → D → D) (A : D →ₗ[ℂ] D) :=
  ∀ t, 0 < t → ∃ M : ℝ, ∀ x, wordNorm G (S t 0 (A x)) ≤ M * wordNorm G x

lemma ShiftLaw.at_zero (w : ShiftLaw G S) (C : Carrier G) (x y : D) :
    Tendsto (fun t => G x (S t 0 y)) (𝓝[>] 0) (𝓝 (G x y)) := by
  rw [← C.form x y]
  refine ((tendsto_const_nhds (x := C.eval x)).inner (𝕜 := ℂ) (w.on_words C y)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [w.action C ht,C.form]

namespace Paired
variable (h : Paired G S A B) (w : ShiftLaw G S) (C : Carrier G)
include h w C

lemma swap : Paired G S B A := by
  intro t ht x y
  rw [w.swapped C.gram ht,neg_zero,← h t ht y x,
    w.swapped C.gram ht 0 (A x),neg_zero,star_star]

theorem zero (x y : D) : G x (A y) = G (B x) y := by
  refine tendsto_nhds_unique (w.at_zero C x (A y)) ((w.at_zero C (B x) y).congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (h t ht x y).symm

lemma compatible (e : C.eval x = C.eval y) : C.eval (A x) = C.eval (A y) := by
  apply C.words.total.eq_of_inner_right ℂ
  intro z
  rw [C.form,C.form,h.zero w C,h.zero w C,← C.form,← C.form,e]

theorem commutes (ht : 0 < t) (x : D) :
    C.eval (A (S t 0 x)) = C.eval (S t 0 (A x)) := by
  apply C.words.total.eq_of_inner_right ℂ
  intro z
  rw [C.form,C.form,h.zero w C,h t ht z x]

end Paired
end ChargeLimit.Heat
