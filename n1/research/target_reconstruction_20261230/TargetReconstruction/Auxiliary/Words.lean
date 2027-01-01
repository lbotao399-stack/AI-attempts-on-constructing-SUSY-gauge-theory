import Batteries.Tactic.OpenPrivate
import TargetReconstruction.Auxiliary.Two
import TargetReconstruction.Statements.ComparedWords

/-! # The comparison for whole words suffices

`wordsFromFields`: the clause for single fields gives the one for whole words. `reflectionFromWords`: the clause for whole words and the exact positivity of the auxiliary integral give the positivity of every limit of the cutoffs. Both are closed; the comparison itself is a hypothesis and stays open. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

open private past_product positive_form form_bound from TargetReconstruction.Auxiliary.Two

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}

theorem wordsFromFields : WordsFromFields := by
  intro c p N β Z X m C
  refine ⟨⟨C.β', C.u, C.M, fun t n w => product (C.Y t n) w, ?_⟩⟩
  intro k w w' hw hr ε hε
  obtain ⟨δ, hδ, hclose⟩ := C.close k w w' hw hr
  obtain ⟨t, ht, hclose⟩ := ((hδ.eventually (gt_mem_nhds hε)).and hclose).exists
  have hwords : ∀ᶠ n in atTop, ∀ i, InPast (product (C.Y t n) (w i)) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨⟨_, _, hcompact, _⟩, hhalf⟩ := hw i
    exact past_product C.past t hcompact hhalf
  refine ⟨t, ?_⟩
  filter_upwards [C.nonneg t, hwords, hclose] with n h1 h2 h3
  exact ⟨h1, h2, fun θ hθ i j => (h3 θ hθ i j).trans ht.le⟩

/-- The adjoint of the raw labels, with trivial rotations. Only the adjoint is used. -/
private def wordOps (X : RawArray p N Z) : Ops X.R where
  star := { toFun := fun r => X.θ • r, map_add' := smul_add _, map_smul' := fun z r => (X.semilinear _ _ _).trans (by rw [X.θ_conj]) }
  rot := 1
  finite v := ⟨Submodule.span ℂ {v}, inferInstance, Submodule.mem_span_singleton_self v, fun _ _ h => h⟩
  polynomial v r := ⟨MvPolynomial.C (r v), fun _ _ => (MvPolynomial.eval_C _).symm⟩

theorem reflectionFromWords : ReflectionFromWords := by
  intro pos c p N β Z X m hc hd hN C φ S hφ hS k a w w' hw hr
  refine positiveFromApproximate X.R (wordOps X) (p m) (fun n => X.value c β m (φ n)) (S m) hd (hS m) ?_ k a w w' hw hr
  intro k z w w' hw hr ε hε
  obtain ⟨t, h⟩ := C.close k w w' hw hr (ε / ((∑ i, ‖z i‖)^2 + 1)) (by positivity)
  refine (hφ.tendsto_atTop.eventually (p := fun n => ∃ r : ℝ, 0 ≤ r ∧ ‖∑ i, ∑ j, conj (z i) * z j * X.value c β m n (w' i ++ w j) - r‖ ≤ ε) ?_).frequently
  filter_upwards [hN, h] with n hn h
  obtain ⟨hun, hX, hest⟩ := h
  obtain ⟨θ, hθ⟩ := exists_mirror (N m n)
  obtain ⟨r, hr0, he⟩ := positive_form (C.β' t n) (C.u t n) (C.M t n) pos hc hn hun hθ z hX
  refine ⟨r, hr0, ?_⟩
  rw [← he]
  refine (form_bound z (hest θ hθ)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end
end TargetReconstruction
