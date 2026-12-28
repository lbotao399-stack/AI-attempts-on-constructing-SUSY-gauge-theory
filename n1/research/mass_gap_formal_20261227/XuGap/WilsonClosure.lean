import XuGap.WilsonOperations
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Locality by the closed span of the actual separated words

No termwise locality hypothesis on divergent scalar coefficients
is needed. Test the integral on the quotient by the closed subspace.
-/
noncomputable section
open Filter MeasureTheory Topology Set
namespace XuGap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [CompleteSpace E] (A : WilsonWord E) (F : FinitePart)

theorem WilsonWord.integrated_closure (M : Submodule ℂ E)
    (h : ∀ t, 0 ≤ t → A.field t ∈ M) :
    A.integrated F ∈ M.topologicalClosure := by
  let P := M.topologicalClosure
  letI : IsClosed (P : Set E) := M.isClosed_topologicalClosure
  let Q : E →L[ℂ] E ⧸ P := P.mkQ.mkContinuous 1
    (fun x => by rw [one_mul]; exact Submodule.Quotient.norm_mk_le P x)
  apply (Submodule.Quotient.mk_eq_zero P).mp
  exact A.kernel F Q (fun t ht =>
    (Submodule.Quotient.mk_eq_zero P).mpr (M.le_topologicalClosure (h t ht)))

theorem WilsonWord.bounded_approx (M : Submodule ℂ E)
    (h : ∀ t, 0 ≤ t → A.field t ∈ M) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 (A.integrated F)) ∧
      ∀ n, u n ∈ M ∧ ‖u n‖ ≤ ‖A.integrated F‖+1 := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (show A.integrated F ∈ closure (M : Set E) from A.integrated_closure F M h)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.norm.eventually
    (gt_mem_nhds (show ‖A.integrated F‖ < ‖A.integrated F‖+1 by linarith)))
  refine ⟨fun n => f (n+N),ht.comp (tendsto_add_atTop_nat N),fun n => ?_⟩
  exact ⟨hf _,(hN (n+N) (Nat.le_add_left _ _)).le⟩

#print axioms XuGap.WilsonWord.integrated_closure
#print axioms XuGap.WilsonWord.bounded_approx

end XuGap
