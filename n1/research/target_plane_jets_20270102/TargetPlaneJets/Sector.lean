import TargetPlaneJets.Uniform
import TargetGradedClusters.Final

/-! The geometry is fixed before the powers and spectator norms. The order of the local estimate can change with the desired number of derivatives. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
def Input (o : V → Bool) (v : Fin (n+1) → V) (a : Chart (4*(n+1)))
    (u : GoT.E4) (D c : ℝ) (e : Index n → Fin 4) (A : Index n → Finset (Fin (n+1)))
    (W : Index n → List (V × Test 4) → ℂ)
    (T : Index n → Test (4*(n+1)) →L[ℂ] ℂ) : Prop :=
  ∀ k : ℕ, ∃ (m : ℕ) (K L : ℝ), 0 ≤ L ∧ ∀ z,
    LocalData o v (W z) a m (arrangement u z) (diam (arrangement u z))
      D (e z) (A z) c (k+(4*n+1)) K L ∧
    ActsOnProducts (o ∘ v) a m (book (W z) v) (T z)

theorem sector_prices (a : Chart (4*(n+1))) {δ : ℝ} (b : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/16 ∧
      ∀ (u : GoT.E4) (D : ℝ), 1 ≤ D →
      ∃ (e : Index n → Fin 4) (A : Index n → Finset (Fin (n+1))),
        (∀ z, D ≤ diam (arrangement u z) →
          Split (arrangement u z) (diam (arrangement u z) / aspect (Fin (n+1))) (e z) (A z)) ∧
        ∀ (o : V → Bool) (v : Fin (n+1) → V)
          (W : Index n → List (V × Test 4) → ℂ)
          (T : Index n → Test (4*(n+1)) →L[ℂ] ℂ),
          Input o v a u D c e A W T → Prices a δ T := by
  obtain ⟨c,B,h₁,h₂,h₃,w⟩ := all_diameters (Fin (n+1))
  refine ⟨c,h₁,h₂,?_⟩
  intro u D d
  choose e A split g using fun z : Index n => w (arrangement u z) _ D (diam_cases _) d
  refine ⟨e,A,split,?_⟩
  intro o v W T input k
  obtain ⟨m,K,L,r,H⟩ := input k
  obtain ⟨C,s,t⟩ := transfer a b m
  let M := k + (4*n+1)
  have a' := prefactor_nonneg (Fin (n+1)) B K L d M
  refine ⟨order (n+1) m,C * prefactor (Fin (n+1)) B K L D M,mul_nonneg s a',?_⟩
  intro z f Y h y
  have v₀ : lengthScale z ≤ 1 + diam (arrangement u z) := by
    rw [lengthScale,add_comm]
    exact add_le_add_right (lower _ _) _
  have v₁ := zero_le_one.trans (length_ge z)
  obtain ⟨data,act⟩ := H z
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v₁ v₀ M) (norm_nonneg _)).trans ?_
  refine t _ _ _ act _ _ (pow_nonneg (v₁.trans v₀) _) a' ?_ f Y h y
  intro test weight wt test'
  obtain ⟨f₀,f₁⟩ := data.2.2 test weight wt test'
  exact g z _ _ _ K L M wt r (by unfold M; omega) (book_zero data.1 v test)
    (book_pure data.2.1 v test) f₀ f₁

end
end TargetPlaneJets

#print axioms TargetPlaneJets.Input
#print axioms TargetPlaneJets.sector_prices
