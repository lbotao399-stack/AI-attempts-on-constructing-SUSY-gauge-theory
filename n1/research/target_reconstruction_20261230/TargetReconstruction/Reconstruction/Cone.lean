import TargetReconstruction.Reconstruction.Nodes
import TargetReconstruction.Reconstruction.Coordinates
import GoT.Lib.Band
import GoT.Proof.SymbolBound

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section


/-- The donor symbol is the transform with the Lorentz pairing in the target coordinates. -/
theorem symbol_pull (f : TargetReconstruction.Test) (p : Space) :
    PoincareRep.symbol (pull f) (toOld p) =
      ∫ a : Space, exp (I * lorentzForm p a) * f a := by
  unfold PoincareRep.symbol
  rw [← integral_toOld]
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  rw [pull_toOld, lorentzForm_toOld, mul_comm (f a)]
  simp only [mul_comm (toOld a _) (toOld p _)]

/-- The spectral norm estimate with bound zero applies to symbols vanishing on the cone. -/
theorem closedCone : ClosedCone := by
  intro H _ _ _ U hU f hf ψ
  have hz (q : E4) (hq : q ∈ GoT.forwardCone) : ‖PoincareRep.symbol (pull f) q‖ ≤ 0 := by
    obtain ⟨p, rfl⟩ := toOld.surjective q
    rw [symbol_pull, hf p hq.1 (by rw [lorentzForm_self_toOld]; exact sub_nonneg.mpr hq.2), norm_zero]
  have b := GoT.Proof.SymbolBound H U GoT.forwardCone Band.isClosed_forwardCone hU (pull f) 0 hz ψ
  rw [zero_mul, ← integral_toOld] at b
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [pull_toOld] using b

end
end TargetReconstruction.Donor

