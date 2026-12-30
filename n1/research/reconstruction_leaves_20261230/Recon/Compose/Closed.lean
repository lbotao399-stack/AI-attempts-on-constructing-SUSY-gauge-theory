import Recon.Stmt.Closed

/-! # `AverageClosed` from its nodes -/

open Recon.Closed

theorem Recon.averageClosed_of (small : VariationSmall) (average : AverageSmall) : LatticeDag.Ring.AverageClosed := by
  intro T sp ro ch ru fi re q mu inj S A inv diff
  obtain ⟨δ, r, δ0, r0, h⟩ := small T sp ro ch fi re q mu inj S
  exact ⟨δ, r, δ0, r0, average T sp ro ch ru S.order _ A δ r (fun t _ => S.D_mem _ _ _ mu.φ_dim.1 _ mu.φ_dim.1) inv diff h⟩

#print axioms Recon.averageClosed_of
