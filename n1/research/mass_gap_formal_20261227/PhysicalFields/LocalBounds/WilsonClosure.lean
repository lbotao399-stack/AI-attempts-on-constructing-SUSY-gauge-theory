import LocalBounds.ReadWilson
import LocalBounds.PairClosure

/-!
# Wilson integration and closed complex subspaces

This uses the prescribed single finite part. It does not require
membership of each individual point coefficient or vanishing of the
integral of the remainder.
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
open Compose
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]

theorem Compose.wilson_closed (F : FinitePart) (A : WilsonWord E)
    (N : Submodule ℂ E) (closed : IsClosed (N : Set E))
    (h : ∀ t, 0 ≤ t → A.field t ∈ N) : A.integrated F ∈ N := by
  letI : IsClosed (N : Set E) := closed
  let q : E →L[ℂ] (E ⧸ N) := N.mkQ.mkContinuous 1 fun v => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le N v
  have zero (t : ℝ) (ht : 0 ≤ t) : q (A.field t) = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr (h t ht)
  have out := radial_evaluation F A q (f:=fun _ => 0) zero
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change q _ = 0
  refine out.unique ?_
  simpa only [intervalIntegral.integral_zero] using F.constant (0:E ⧸ N)

theorem Compose.wilson_closure (F : FinitePart) (A : WilsonWord E) (N : Submodule ℂ E)
    (h : ∀ t, 0 ≤ t → A.field t ∈ N) : A.integrated F ∈ N.topologicalClosure :=
  wilson_closed F A _ isClosed_closure fun t ht => subset_closure (h t ht)

#print axioms XuGap.Compose.wilson_closed
#print axioms XuGap.Compose.wilson_closure
end XuGap
