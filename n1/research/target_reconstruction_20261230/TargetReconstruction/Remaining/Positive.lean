import Batteries.Tactic.OpenPrivate
import TargetReconstruction.Auxiliary.Two
import TargetReconstruction.Statements.Remaining

/-! # Reflection positivity for raw labels: `ReflectionFromComparison`

The argument is that of `positiveFromTwo`; `RawArray.value` stands in place of the value of site fields, and the comparison is used at one large `t` only. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

open private past_product positive_form form_bound from TargetReconstruction.Auxiliary.Two

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-- The adjoint of the raw labels, with trivial rotations. Only the adjoint is used. -/
private def adjointOps (X : RawArray p N Z) : Ops X.R where
  star := { toFun := fun r => X.θ • r, map_add' := smul_add _, map_smul' := fun z r => (X.semilinear _ _ _).trans (by rw [X.θ_conj]) }
  rot := 1
  finite v := ⟨Submodule.span ℂ {v}, inferInstance, Submodule.mem_span_singleton_self v, fun _ _ h => h⟩
  polynomial v r := ⟨MvPolynomial.C (r v), fun _ _ => (MvPolynomial.eval_C _).symm⟩

theorem reflectionFromComparison : ReflectionFromComparison := by
  intro pos c p N β Z X m hc hd hN C φ S hφ hS k a w w' hw hr
  refine positiveFromApproximate X.R (adjointOps X) (p m) (fun n => X.value c β m (φ n)) (S m) hd (hS m) ?_ k a w w' hw hr
  intro k z w w' hw hr ε hε
  obtain ⟨δ, hδ, hclose⟩ := C.close k w w' hw hr
  have hlim : Tendsto (fun t => (∑ i, ‖z i‖)^2 * δ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul ((∑ i, ‖z i‖)^2)
  obtain ⟨t, ht, hclose⟩ := ((hlim.eventually (gt_mem_nhds hε)).and hclose).exists
  have hwords : ∀ᶠ n in atTop, ∀ i, InPast (product (C.Y t n) (w i)) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨⟨_, _, hcompact, _⟩, hhalf⟩ := hw i
    exact past_product C.past t hcompact hhalf
  refine (hφ.tendsto_atTop.eventually (p := fun n => ∃ r : ℝ, 0 ≤ r ∧ ‖∑ i, ∑ j, conj (z i) * z j * X.value c β m n (w' i ++ w j) - r‖ ≤ ε) ?_).frequently
  filter_upwards [hN, C.nonneg t, hwords, hclose] with n hn hun hX hest
  obtain ⟨θ, hθ⟩ := exists_mirror (N m n)
  obtain ⟨r, hr0, he⟩ := positive_form (C.β' t n) (C.u t n) (C.M t n) pos hc hn hun hθ z hX
  refine ⟨r, hr0, ?_⟩
  rw [← he]
  exact (form_bound z (hest θ hθ)).trans (le_of_lt ht)

end
end TargetReconstruction
