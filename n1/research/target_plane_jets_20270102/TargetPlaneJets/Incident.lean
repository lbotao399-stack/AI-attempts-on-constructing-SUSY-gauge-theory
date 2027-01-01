import TargetPlaneJets.Read
import TargetPlaneJets.Diagonal
import TargetPlaneJets.Weights

/-! Use the very same test as in the summable transform for a diagonal term in a Ward identity. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
variable (χ : Test (4*(n+1))) (hc : HasCompactSupport ⇑χ)
  {a : Local n} {δ : ℝ} {T : Index n → Test (4*(n+1)) →L[ℂ] ℂ}
  (s : Fits a δ χ) (q : Prices a δ T)
variable {m : ℕ}

theorem actual_merged (u : GoT.E4) (z : Index n) (x : Local n)
    (f : Fin (m+1) → Fin (n+1)) (p : Chart (4*m)) :
    testAt χ hc [] z (merge f p) x =
      χ x * Complex.exp (linearPhase (insertOrigin p) (place u z x ∘ f)) := by
  have e := actual_test χ hc u z x [] (conserving (merge f p))
  simpa only [forget_insert,List.map_nil,List.prod_nil,one_mul,restrict_phase] using e

include s q in
theorem evaluation (f : Fin (m+1) → Fin (n+1)) (p : Chart (4*m)) :
    HasSum (fun z => T z (testAt χ hc [] z (merge f p))) (reduced χ hc T (merge f p)) :=
  (finite_price χ hc offset_smooth s q [] _).hasSum

include s q in
theorem mapped_jet (h : ℤ) (f : Fin (m+1) → Fin (n+1)) {k : ℕ}
    {P : Chart (4*m) → ℂ} (hp : RegularFactor k P) (p : Chart (4*m)) :
    jet h (fun v => P v * reduced χ hc T (merge f v)) p =
      P p * jet (h-k) (reduced χ hc T) (merge f p) :=
  pullback h hp (merge f) (reduced_smooth χ hc s q) p

include s q in
theorem incident (f : Fin (m+1) → Fin (n+1)) (p : Chart (4*m))
    {Δ : Fin m → ℤ} {level : Fin m → ℕ} {A : Finset (Fin m)}
    {σ D : ℤ} {k e : ℕ}
    (law : 8 + ∑ i ∈ A, (Δ i - 8) + σ = D + 2*(k:ℤ) + 4*(e:ℤ))
    {P : Chart (4*m) → ℂ} (hp : RegularFactor k P) :
    jet (budget Δ level Finset.univ σ) (fun v => P v * reduced χ hc T (merge f v)) p =
      P p * jet ((D + 4*((∑ i ∈ A, level i) + e : ℕ) +
        ∑ i ∈ Finset.univ \ A, (Δ i + 4*(level i:ℤ) - 8))/2)
        (reduced χ hc T) (merge f p) := by
  rw [merge_budget Δ level (Finset.subset_univ A) (level_rule Δ level law)]
  exact mapped_jet χ hc s q _ _ hp p

end
end TargetPlaneJets

#print axioms TargetPlaneJets.actual_merged
#print axioms TargetPlaneJets.evaluation
#print axioms TargetPlaneJets.mapped_jet
#print axioms TargetPlaneJets.incident
