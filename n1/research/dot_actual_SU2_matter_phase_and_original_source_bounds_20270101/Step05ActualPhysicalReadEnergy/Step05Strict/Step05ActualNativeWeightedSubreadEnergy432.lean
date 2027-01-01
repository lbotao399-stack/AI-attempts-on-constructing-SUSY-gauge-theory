import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Generic finite injective subread estimate; actual identity
channel and noise rows supply the two disjoint embeddings. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 200000
variable {I J A B:Type}[Fintype I][Fintype J][Fintype A][Fintype B]

theorem rawTopNativeWeightedSubreadEnergy432 (F:A→ℝ)(D:B→ℝ)(q:I⊕J→ℝ)
    (i:A→I)(j:B→J)(hi:Function.Injective i)(hj:Function.Injective j)
    (α β:ℝ)(hα:0≤α)(hβ:0≤β)
    (hF:∀a,q (.inl (i a))=Real.sqrt α*F a)
    (hD:∀b,q (.inr (j b))=Real.sqrt β*D b):
    α*∑a,F a^2+β*∑b,D b^2≤∑k,q k^2:=by
  classical
  have h1:α*∑a,F a^2≤∑x:I,q (.inl x)^2:=by
    calc
      _=∑a:A,α*F a^2:=by rw [Finset.mul_sum]
      _=∑a:A,q (.inl (i a))^2:=by
        apply Finset.sum_congr rfl
        intro a _
        rw [hF,mul_pow,Real.sq_sqrt hα]
      _=∑x∈Finset.univ.image i,q (.inl x)^2:=by rw [Finset.sum_image (fun a _ b _ h=>hi h)]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have h2:β*∑b,D b^2≤∑x:J,q (.inr x)^2:=by
    calc
      _=∑b:B,β*D b^2:=by rw [Finset.mul_sum]
      _=∑b:B,q (.inr (j b))^2:=by
        apply Finset.sum_congr rfl
        intro b _
        rw [hD,mul_pow,Real.sq_sqrt hβ]
      _=∑x∈Finset.univ.image j,q (.inr x)^2:=by rw [Finset.sum_image (fun a _ b _ h=>hj h)]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  rw [Fintype.sum_sum_type]
  exact add_le_add h1 h2

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeightedSubreadEnergy432
