import PairedWords.Strict
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Finite smooth partitions preserve the support of a compact Schwartz test. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff Manifold

variable {J : Type} [Fintype J]

theorem schwartz_sum (g : J → Test) (x : E4) :
    (∑ j, g j) x = ∑ j, g j x := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,SchwartzMap.add_apply,ih]

theorem split_test {f : Test} (hf : HasCompactSupport f) (U : J → Set E4)
    (ho : ∀ j, IsOpen (U j)) (hc : tsupport f ⊆ ⋃ j, U j) :
    ∃ g : J → Test, (∑ j, g j) = f ∧ ∀ j, tsupport (g j) ⊆ tsupport f ∩ U j := by
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E4) (isClosed_tsupport f) U ho hc
  let w := fun j : J => (ρ j : E4 → ℝ)
  have hw (j : J) : ContDiff ℝ ∞ (w j) := (ρ j).contMDiff.contDiff
  let g := fun j => (HasCompactSupport.smul_left (f := w j) hf).toSchwartzMap
    ((hw j).smul f.smooth')
  refine ⟨g,?_,fun j => Set.subset_inter (tsupport_smul_subset_right (w j) f)
    ((tsupport_smul_subset_left (w j) f).trans (hρ j))⟩
  ext x
  rw [schwartz_sum]
  change ∑ j, w j x • f x = f x
  rw [← Finset.sum_smul]
  by_cases h : x ∈ tsupport f
  · have e := ρ.sum_eq_one h
    rw [finsum_eq_sum_of_fintype] at e
    rw [show ∑ j, w j x = 1 from e,one_smul]
  · rw [image_eq_zero_of_nmem_tsupport h,smul_zero]

#print axioms PairedWords.schwartz_sum
#print axioms PairedWords.split_test

end PairedWords
end
