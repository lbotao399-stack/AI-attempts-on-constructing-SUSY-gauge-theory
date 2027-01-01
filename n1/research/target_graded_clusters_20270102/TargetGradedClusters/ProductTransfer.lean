import TargetGradedClusters.Lists

/-! Pass from the local product estimates to smooth joint tests for the same distribution, with unchanged decay in the box centers. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset TargetEnclosingTest
variable {n : ℕ} {V : Type*}
def Fits {d : ℕ} (a : Chart d) (δ : ℝ) (f : Test d) : Prop :=
  tsupport ⇑f ⊆ openCube d a ∧
    ∀ x ∈ Function.support ⇑f, ∀ i, a i+δ ≤ x i ∧ x i ≤ a i+1-δ

def Size {d : ℕ} (m : ℕ) (f : Test d) (Y : ℝ) : Prop :=
  0 ≤ Y ∧ (∀ x, ‖f x‖ ≤ Y) ∧ ∀ x, ‖iteratedFDeriv ℝ m ⇑f x‖ ≤ Y

def order (n m : ℕ) := n*m + 4*n + 2

theorem transfer (a : Chart (4*(n+1))) {δ : ℝ} (b : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : Fin (n+1) → Bool) (A : (Fin (n+1) → Test 4) → Table (Fin (n+1)))
        (T : Test (4*(n+1)) →L[ℂ] ℂ), ActsOnProducts p a m A T →
        ∀ z B : ℝ, 0 ≤ z → 0 ≤ B →
        (∀ u w, (∀ i, 0 ≤ w i) → Tests a m u w →
          z * ‖connected p (A u) univ‖ ≤ B * ∏ i, w i) →
        ∀ (f : Test (4*(n+1))) (Y : ℝ), Fits a δ f → Size (order (n+1) m) f Y →
          z * ‖T f‖ ≤ C * B * Y := by
  obtain ⟨D,d,q⟩ := profile_bound a b m
  refine ⟨D*(2*(2:ℝ)^(4*(n+1))),by positivity,?_⟩
  intro p A T e z B hz hB v f Y t y
  have h (ν : Fin (4*(n+1)) → ℤ) :
      z * ‖T (mode a b ν)‖ ≤ (B*D) * ((radius ν:ℝ)+1)^((n+1)*m) := by
    obtain ⟨w,r,l,k⟩ := q ν
    rw [e _ _ r l _ (product_modes a b ν),mul_assoc,← k]
    exact v _ _ r l
  exact (distribution_bound (d:=4*n+3) a b T ((n+1)*m) hz (mul_nonneg hB d) h f t.1 t.2
    y.1 y.2.1 y.2.2).trans_eq (by rw [show 4*n+3+1 = 4*(n+1) by omega]; ring)

end
end TargetGradedClusters

#print axioms TargetGradedClusters.Fits
#print axioms TargetGradedClusters.Size
#print axioms TargetGradedClusters.order
#print axioms TargetGradedClusters.transfer
