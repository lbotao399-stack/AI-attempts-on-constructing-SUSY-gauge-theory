import TargetGradedClusters.Profiles
import TargetGradedClusters.Diameter

/-! All subwords come from one reading of ordered lists. Marks at coinciding points remain separate. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset TargetEnclosingTest
variable {n : ℕ} {V : Type*}
def book (W : List (V × Test 4) → ℂ) (v : Fin n → V) (u : Fin n → Test 4) : Table (Fin n) :=
  fun S => W ((S.sort (· ≤ ·)).map fun i => (v i, u i))

theorem book_zero {W : List (V × Test 4) → ℂ} (e : W [] = 1)
    (v : Fin n → V) (u : Fin n → Test 4) :
    book W v u ∅ = 1 := by simp [book,e]

def Graded (o : V → Bool) (W : List (V × Test 4) → ℂ) : Prop :=
  ∀ z, W z ≠ 0 → (z.map fun i => if o i.1 then (-1:ℂ) else 1).prod = 1

theorem book_pure {W : List (V × Test 4) → ℂ} {o : V → Bool}
    (b : Graded o W) (v : Fin n → V) (u : Fin n → Test 4) :
    Pure (o ∘ v) (book W v u) := by
  intro S h
  have d := b _ h
  rw [List.map_map,← List.prod_toFinset _ (S.sort_nodup (· ≤ ·)),Finset.sort_toFinset] at d
  exact d

def ActsOnProducts (p : Fin n → Bool) (a : Chart (4*n)) (m : ℕ)
    (A : (Fin n → Test 4) → Table (Fin n))
    (T : Test (4*n) →L[ℂ] ℂ) : Prop :=
  ∀ u w, (∀ i, 0 ≤ w i) → Tests a m u w →
    ∀ f : Test (4*n), ProductOf u f → T f = connected p (A u) univ

end
end TargetGradedClusters

#print axioms TargetGradedClusters.book
#print axioms TargetGradedClusters.book_zero
#print axioms TargetGradedClusters.Graded
#print axioms TargetGradedClusters.book_pure
#print axioms TargetGradedClusters.ActsOnProducts
