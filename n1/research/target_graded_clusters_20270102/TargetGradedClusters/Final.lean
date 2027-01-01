import TargetGradedClusters.Moments

/-! The sector version of (9) and (10) together. The box tests may vary at every site subject only to one zeroth and one top derivative bound. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset TargetEnclosingTest
variable {n : ℕ} {V : Type*}
theorem all_box_moments (a : Chart (4*(n+1))) {δ : ℝ} (b : 0 < δ) (m : ℕ) :
    ∃ c B C : ℝ, 0 < c ∧ c ≤ 1/16 ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (u : GoT.E4) (D : ℝ), 1 ≤ D →
      ∃ (e : Index n → Fin 4) (A : Index n → Finset (Fin (n+1))),
        (∀ z, D ≤ diam (arrangement u z) →
          Split (arrangement u z) (diam (arrangement u z) / aspect (Fin (n+1))) (e z) (A z)) ∧
        ∀ (o : V → Bool) (v : Fin (n+1) → V)
          (W : Index n → List (V × Test 4) → ℂ)
          (T : Index n → Test (4*(n+1)) →L[ℂ] ℂ) (k M : ℕ) (K L Y : ℝ),
          4*n+k < M → 0 ≤ L → 0 ≤ Y →
          (∀ z, LocalData o v (W z) a m (arrangement u z) (diam (arrangement u z))
            D (e z) (A z) c M K L) →
          (∀ z, ActsOnProducts (o ∘ v) a m (book (W z) v) (T z)) →
          ∀ f : Index n → Test (4*(n+1)),
            (∀ z, Fits a δ (f z)) → (∀ z, Size (order (n+1) m) (f z) Y) →
            Summable (fun z => scaleAt u z ^ k * ‖T z (f z)‖) ∧
            ∑' z, scaleAt u z ^ k * ‖T z (f z)‖ ≤
              C * prefactor (Fin (n+1)) B K L D M * Y * ((4:ℝ)^(4*n) * 2) := by
  obtain ⟨c,B,C,z,h,q,w,r⟩ := rapid (V:=V) a b m
  refine ⟨c,B,C,z,h,q,w,?_⟩
  intro u D d
  choose e A s l using fun z : Index n => r (arrangement u z) _ D (diam_cases _) d
  refine ⟨e,A,s,?_⟩
  intro o v W T k M K L Y m' l' y h₀ h₁ f h₂ h₃
  have g := prefactor_nonneg (Fin (n+1)) B K L d M
  exact moments u m' (by positivity) (fun z => T z (f z))
    (fun z => l z o v (W z) (T z) M K L (by omega) l' (h₀ z) (h₁ z) _ _ (h₂ z) (h₃ z))

end
end TargetGradedClusters

#print axioms TargetGradedClusters.all_box_moments
