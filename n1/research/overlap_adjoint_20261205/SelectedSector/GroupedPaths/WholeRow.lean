import GroupedPaths.PairCap
import OriginalActualWickPhysicalKey851

/-! A complete row is the dependent sum of all endpoint path types. Projection to one output recovers its exact signed entry. A word injects into the full physical signed key set. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {Ω K Out : Type} {α : ℝ} {n : ℕ}

def Paths.bundle [Fintype Out] (A : Paths Ω α K Out) (i : K) : Entry Ω α :=
  Entry.collect (A.get i) (hasSum_fintype _).summable

theorem Paths.bundle_total [Fintype Out] (A : Paths Ω α K Out) (i : K) :
    (A.bundle i).total = A.row i := by
  rw [Paths.bundle, Entry.collect_total, tsum_fintype]
  rfl

theorem Entry.partial_le (A : Entry Ω α) (u : Finset A.Path) :
    ∑ p ∈ u, A.weight p ≤ A.total :=
  A.finite.sum_le_tsum u (fun p _ => A.weight_nn p)

theorem Paths.restricted [Fintype K] (C : Paths Ω α K K) (key : Fin n ↪ K) (i : Fin n)
    (u : Finset (Σ j : Fin n, (C.get (key i) (key j)).Path)) :
    ∑ p ∈ u, (C.get (key i) (key p.1)).weight p.2 ≤ C.row (key i) := by
  let F := fun j => C.get (key i) (key j)
  let D := Entry.collect F (hasSum_fintype _).summable
  refine le_trans (D.partial_le u) ?_
  rw [show D.total = ∑ j, C.price (key i) (key j) by
    rw [show D.total = ∑' j, (F j).total from Entry.collect_total _ _, tsum_fintype]
    rfl]
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => C.nonneg (key i) j)

variable [Fintype Out] (A : Paths Ω α K Out)

theorem Paths.at_output [DecidableEq Out] (ha : 0 ≤ α) (x : Ω) (i : K) (y : Out) :
    (∑' p : (A.bundle i).Path, if p.1 = y then (A.bundle i).value x p else 0) = A.read x i y := by
  have sm : Summable (fun p : Σ j, (A.get i j).Path =>
      if p.1 = y then (A.get i p.1).value x p.2 else 0) := by
    refine Summable.of_norm_bounded ((A.bundle i).summable ha x).norm ?_
    intro p
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  rw [show (∑' p : (A.bundle i).Path, if p.1 = y then (A.bundle i).value x p else 0) =
      ∑' j, ∑' p : (A.get i j).Path, if j = y then (A.get i j).value x p else 0 from
        sm.tsum_sigma, tsum_eq_single y]
  · simp only [if_true]
    rfl
  · intro j hj
    simp [hj]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.bundle
#print axioms XuGap.GroupedPaths.Paths.bundle_total
#print axioms XuGap.GroupedPaths.Entry.partial_le
#print axioms XuGap.GroupedPaths.Paths.restricted
#print axioms XuGap.GroupedPaths.Paths.at_output
