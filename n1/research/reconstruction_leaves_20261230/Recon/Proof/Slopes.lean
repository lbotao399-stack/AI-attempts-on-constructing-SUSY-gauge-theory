import Recon.Proof.FamilyTools

/-! # The node `Slopes`: the slope of the coupling is bounded from both sides, also in the limit -/

noncomputable section
open Filter Set Topology
open LatticeDag.Energy

namespace Recon.Family
open Recon.FamLim

theorem slopes : Slopes := by
  intro X g c D P d _ h
  obtain ⟨a, a0, ha⟩ := g.rate
  obtain ⟨C, hC⟩ := g.coupling
  refine ⟨a, a0, C, fun i l x hx => ?_⟩
  have t := (Complex.continuous_re.tendsto _).comp ((h.b i l).tendsto_at (mem g hx))
  exact ⟨ge_of_tendsto' t fun j => rate_le g ha i _ hx, le_of_tendsto' t fun j => (Complex.re_le_norm _).trans ((hC i _).2 _ (mem g hx))⟩

example : Slopes := slopes

end Recon.Family
#print axioms Recon.Family.slopes
