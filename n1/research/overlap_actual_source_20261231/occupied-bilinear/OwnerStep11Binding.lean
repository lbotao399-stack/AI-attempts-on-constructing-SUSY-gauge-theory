import Paper.Step11
import OwnerExactPair

/-! Bind the earlier exact actual-owner normalized single source to the
literal existing Step11 index/plaquette acceptance. No new regularity or
physical cutoff fit is invented; the original divisibility and collar
premises are retained. -/
namespace Step17Source.Occupied.Exact
open Paper Step17Source.Bilinear
open scoped Matrix.Norms.L2Operator
noncomputable section

/-- Existing Step11's integrated chiral selection, on the actual owner
auxiliary source with its nonzero integrated vacuum. The target and owner
one-point numerators vanish before any division. -/
theorem admittedOwnerChiralZero : ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
    ∀ (N : ℕ+), (∃ M : ℕ+, N = M*2*B) → ∀ (β : ℝ) (c : Paper.SU2 → ℝ),
      Paper.IsCutoff c → (∀ g, c g ≠ 0 → ‖g.val - 1‖ ≤ ε) →
      ∀ (x : Paper.Lattice N) (u : Bool),
        actualOwnerIntegral β c (fun _ => Paper.plainBilinear x u) = 0 ∧
        Paper.latticeIntegral β c (fun U => Paper.latticeField x U (.bilinear u)) = 0 := by
  obtain ⟨B₀,H⟩ := Paper.step11
  refine ⟨B₀,?_⟩
  intro B hB
  obtain ⟨ε,hε,_,hsite⟩ := H B hB
  refine ⟨ε,hε,?_⟩
  intro N hN β c hc hsmall x u
  have hv := hsite N hN β c hc hsmall x u
  have hnorm := actualOwnerNormalizedTarget β c x u
  unfold Paper.expectation at hnorm
  rw [hv,zero_div] at hnorm
  have hden := actualOwnerVacuum_ne (N:=N) β c (actualTargetVacuum_nonzero (N:=N) β hc)
  exact ⟨(div_eq_zero_iff.mp hnorm).resolve_right hden, hv⟩

#print axioms admittedOwnerChiralZero
end
end Step17Source.Occupied.Exact
