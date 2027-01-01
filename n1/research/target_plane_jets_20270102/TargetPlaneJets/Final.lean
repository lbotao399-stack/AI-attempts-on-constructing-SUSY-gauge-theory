import TargetPlaneJets.Incident

/-! Sector statement for (10) and (13). Use all power bounds on the same family of connected distributions and the actual finite marked subwords. No estimate on the variation of the sector is used. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
theorem sector_jets (a : Local n) {δ : ℝ} (b : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/16 ∧
      ∀ (u : GoT.E4) (D : ℝ), 1 ≤ D →
      ∃ (e : Index n → Fin 4) (A : Index n → Finset (Fin (n+1))),
        (∀ z, D ≤ diam (arrangement u z) →
          Split (arrangement u z) (diam (arrangement u z) / aspect (Fin (n+1))) (e z) (A z)) ∧
        ∀ (o : V → Bool) (v : Fin (n+1) → V)
          (W : Index n → List (V × Test 4) → ℂ)
          (T : Index n → Test (4*(n+1)) →L[ℂ] ℂ),
          Input o v a u D c e A W T → ∀ (χ : Test (4*(n+1)))
          (hc : HasCompactSupport ⇑χ), Fits a δ χ →
          ContDiff ℝ ∞ (reduced χ hc T) ∧
          (∀ (k : ℕ) (v' : Fin k → Fin (4*n)) (p : Chart (4*n)),
            HasSum (fun z => T z (testAt χ hc (List.ofFn v') z p))
              (iteratedFDeriv ℝ k (reduced χ hc T) p fun i => unitAxis (v' i))) ∧
          (∀ (m k : ℕ) (f : Fin (m+1) → Fin (n+1)) (P : Chart (4*m) → ℂ),
            RegularFactor k P → ∀ (h : ℤ) (p : Chart (4*m)),
              jet h (fun q => P q * reduced χ hc T (merge f q)) p =
                P p * jet (h-k) (reduced χ hc T) (merge f p)) := by
  obtain ⟨c,s,d,go⟩ := sector_prices (V:=V) a b
  refine ⟨c,s,d,?_⟩
  intro u D t
  obtain ⟨e,A,w,g⟩ := go u D t
  refine ⟨e,A,w,?_⟩
  intro o v W T i χ hc h
  have q := g o v W T i
  exact ⟨reduced_smooth χ hc h q,fun _ => reduced_entry χ hc h q,
    fun _ _ f _ hp k => mapped_jet χ hc h q k f hp⟩

end
end TargetPlaneJets

#print axioms TargetPlaneJets.sector_jets
