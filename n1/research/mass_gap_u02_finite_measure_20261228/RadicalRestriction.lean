import XuGap.ModeCount

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Dependence of a minimal word only on restrictions to the kernel
-/

open Function
variable {N k : ℕ} [NeZero N] (A : Kernel N) (s : Skew A)
  (h : Below A k) (e : Even k)
include s h e

theorem missed_kernel (f : Rows N k) (j : Fin k)
    (hm : ∀ z : Row N, z ᵥ* A = 0 → z ⬝ᵥ f j = 0) : orderedWord N k A f = 0 := by
  by_contra hf
  have q := hm _ (dual_kernel A f s h e j)
  rw [dual_pair A f hf,if_pos rfl] at q
  exact one_ne_zero q

theorem same_kernel_row (f : Rows N k) (j : Fin k) (u v : Row N)
    (he : ∀ z : Row N, z ᵥ* A = 0 → z ⬝ᵥ u = z ⬝ᵥ v) :
    orderedWord N k A (update f j u) = orderedWord N k A (update f j v) := by
  apply sub_eq_zero.mp
  change alternatingWord A k (update f j u) - alternatingWord A k (update f j v) = 0
  rw [← AlternatingMap.map_update_sub,alternating_apply]
  apply missed_kernel A s h e _ j
  intro z hz
  rw [update_self,dotProduct_sub,he z hz,sub_self]

theorem same_restriction (f g : Rows N k)
    (he : ∀ z : Row N, z ᵥ* A = 0 → ∀ j, z ⬝ᵥ f j = z ⬝ᵥ g j) :
    orderedWord N k A f = orderedWord N k A g := by
  have t (T : Finset (Fin k)) : orderedWord N k A (T.piecewise f g) = orderedWord N k A g := by
    induction T using Finset.induction_on with
    | empty => rw [piecewise_empty]
    | insert j T hj ih =>
      have u := same_kernel_row A s h e (T.piecewise f g) j (f j) (g j)
        (fun z hz => he _ hz _)
      have v : update (T.piecewise f g) j (g j) = T.piecewise f g := by
        simpa only [piecewise_eq_of_not_mem _ _ _ hj] using update_eq_self j (T.piecewise f g)
      rw [piecewise_insert,u,v,ih]
  simpa only [piecewise_univ] using t univ

#print axioms XuGap.OriginalMeasure.missed_kernel
#print axioms XuGap.OriginalMeasure.same_kernel_row
#print axioms XuGap.OriginalMeasure.same_restriction

end XuGap.OriginalMeasure
