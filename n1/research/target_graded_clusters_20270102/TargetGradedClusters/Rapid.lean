import TargetGradedClusters.ProductTransfer

/-! The joint version of (9). The order of quantifiers fixes the split from the geometry before choosing labels, decay exponent, tests, or distribution. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset TargetEnclosingTest
variable {n : ℕ} {V : Type*}
def LocalData (o : V → Bool) (v : Fin n → V) (W : List (V × Test 4) → ℂ)
    (a : Chart (4*n)) (m : ℕ) (x : Fin n → GoT.E4) (R D : ℝ)
    (e : Fin 4) (A : Finset (Fin n)) (c : ℝ) (M : ℕ) (K L : ℝ) : Prop :=
  W [] = 1 ∧ Graded o W ∧
    ∀ u w, (∀ i, 0 ≤ w i) → Tests a m u w →
      Bound w K (book W v u) ∧
      (D ≤ R → Readings (o ∘ v) x e A (R / aspect (Fin n)) c M L w (book W v u))

theorem rapid (a : Chart (4*(n+1))) {δ : ℝ} (b : 0 < δ) (m : ℕ) :
    ∃ c B C : ℝ, 0 < c ∧ c ≤ 1/16 ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (x : Fin (n+1) → GoT.E4) (R D : ℝ), (R = 0 ∨ Diameter x R) → 1 ≤ D →
        ∃ (e : Fin 4) (A : Finset (Fin (n+1))),
          (D ≤ R → Split x (R / aspect (Fin (n+1))) e A) ∧
          ∀ (o : V → Bool) (v : Fin (n+1) → V) (W : List (V × Test 4) → ℂ)
            (T : Test (4*(n+1)) →L[ℂ] ℂ) (M : ℕ) (K L : ℝ), 0 < M → 0 ≤ L →
            LocalData o v W a m x R D e A c M K L →
            ActsOnProducts (o ∘ v) a m (book W v) T →
            ∀ (f : Test (4*(n+1))) (Y : ℝ), Fits a δ f → Size (order (n+1) m) f Y →
              (1+R)^M * ‖T f‖ ≤ C * prefactor (Fin (n+1)) B K L D M * Y := by
  obtain ⟨c,B,d,h,l,z⟩ := all_diameters (Fin (n+1))
  obtain ⟨C,s,t⟩ := transfer a b m
  refine ⟨c,B,C,d,h,l,s,?_⟩
  intro x R D r q
  have rn : 0 ≤ R := r.elim (fun e => e.ge) fun e => e.1.le
  obtain ⟨e,A,i,k⟩ := z x R D r q
  refine ⟨e,A,i,?_⟩
  intro o v W T M K L c' s' data act
  refine t _ _ _ act _ _ (by positivity) (prefactor_nonneg _ _ _ _ q _) ?_
  intro u w y z'
  obtain ⟨h',e'⟩ := data.2.2 u w y z'
  exact k _ _ _ K L M y s' c' (book_zero data.1 v u) (book_pure data.2.1 v u) h' e'

end
end TargetGradedClusters

#print axioms TargetGradedClusters.LocalData
#print axioms TargetGradedClusters.rapid
