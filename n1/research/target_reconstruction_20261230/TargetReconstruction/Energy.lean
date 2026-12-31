import TargetReconstruction.Statements.EnergyInputs
import TargetReconstruction.EnergyCheck
import TargetReconstruction.WordInputs
import Recon.Proof.FamilyAnalysis
import Recon.Proof.AnalyticMoment
import Recon.Proof.Selection

/-!
# The vacuum energy from two partition functions: proof of `Energy.Selection` and `RootFromEnergy`

`Energy.selection` is closed. It is the analysis of `overlap_vacuum_energy_zero_dec26.md`, §§4-7, without the estimates: the ported proofs of `AnalyticMoment` and `FamilyAnalysis` in `donors/Recon`, and `donors/Recon/Proof/Selection.lean`.
`EnergyInputs` has no proof here, so `rootFromEnergy` is conditional.
-/

namespace TargetReconstruction
noncomputable section

namespace Energy

/-- The same model for the ported proofs, whose structures have the same fields. -/
def Model.donor (X : Model) : LatticeDag.Energy.Model := ⟨X.R, X.lo, X.hi, X.C₁, X.k, X.K, X.V, X.F, X.FP, X.b, X.q⟩

theorem Model.at_donor {X : Model} {δ : ℝ} {i : ℕ} {c : ℕ → ℕ} {H r e : ℝ} : X.donor.At δ i c H r e ↔ X.At δ i c H r e :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem Model.Good.donor {X : Model} (g : X.Good) : X.donor.Good where
  R := g.R
  lo := g.lo
  hi := g.hi
  C₁ := g.C₁
  lt := g.lt
  V := g.V
  size := g.size
  point := g.point
  real := g.real
  ratio := g.ratio
  twist := g.twist
  small := g.small
  coupling := g.coupling
  rate := g.rate
  volume := g.volume
  same := g.same
  shift := g.shift
  growth η hη := let ⟨C, h⟩ := g.growth η hη
    ⟨C, fun i δ hδ c hc H r e a => h i δ hδ c hc H r e (Model.at_donor.1 a)⟩
  sign K ε hε := (g.sign K ε hε).mono fun _ h δ hδ c hc H r e a => h δ hδ c hc H r e (Model.at_donor.1 a)

theorem selection : Selection := fun X g => by
  obtain ⟨c, q, hc, hq, H, r, e, h⟩ := Recon.Select.selection_of Recon.analyticMoment Recon.familyAnalysis X.donor g.donor
  exact ⟨c, q, hc, hq, H, r, e, h.mono fun δ hδ => ⟨fun i => Model.at_donor.1 (hδ.1 i), hδ.2⟩⟩

end Energy

theorem rootFromEnergy : RootFromEnergy := rootFromEnergy_of Energy.selection rootFromWords

/-- **The target from the inputs with the partition functions.** Conditional: `EnergyInputs` is not proved. -/
theorem superYangMills_of_energyInputs (X : EnergyInputs) : Paper.SuperYangMills := rootFromEnergy ⟨X⟩

/-- As statements of existence the two lists of inputs are equivalent. -/
theorem nonempty_energyInputs_iff : Nonempty EnergyInputs ↔ Nonempty WordInputs := energyInputs_iff Energy.selection

end

end TargetReconstruction
