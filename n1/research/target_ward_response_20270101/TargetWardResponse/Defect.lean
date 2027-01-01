import TargetWardResponse.Gauge

/-! The centered insertion retains precisely the forward links of Paper.response, with the spectator on the left. -/

namespace TargetWardResponse
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts
variable (x : Paper.Lattice N) (α : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def forceCentered (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  contract α (fun μ a s => centeredForce x μ a (x,s,a) y ρ σ t w U)

def insertion (β : ℝ) (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  forceCentered x α y ρ σ t w U - shiftCentered x α y ρ σ t β U

def gaugePart (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℂ :=
  contract α (fun μ a s => signedValue (x,μ) a (x,s,a) y ρ σ t β c U)

def difference (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℂ :=
  gaugePart x α y ρ σ t β c U - law β c (shiftCentered x α y ρ σ t β) U

theorem force_eq (β : ℝ) (hc : IsCutoff c) (h : x ≠ y) (U : GaugeField (N*2)) :
    law β c (forceCentered x α y ρ σ t (wilsonFamily N β hc)) U -
      law β c (forceRaw x α y ρ σ t (wilsonFamily N β hc)) U =
      gaugePart x α y ρ σ t β c U := by
  let w := wilsonFamily N β hc
  let F := fun μ a s => centeredForce x μ a (x,s,a) y ρ σ t w
  let G := fun μ a s V => spectator (x,s,a) y ρ σ t V * linkForce (opposite N) w x μ a V
  rw [← law_sub]
  change law β c (fun V => contract α (fun μ a s => F μ a s V) -
    contract α (fun μ a s => G μ a s V)) U = _
  simp_rw [← contract_sub]
  rw [contract_law α β c (fun μ a s V => F μ a s V - G μ a s V)]
  refine contract_congr α fun μ a s => ?_
  by_cases hw : wilsonWeight β c U = 0
  · change _ = law β c (signedPair (x,μ) a (x,s,a) y ρ σ t) U
    simp [TargetForceContacts.law, nativeDensity, hw]
  change nativeDensity β c (F μ a s U - G μ a s U) U / vacuumZ N β c = _
  unfold F G w
  rw [split_force _ _ _ _ _ _ _ _ β hc h U hw, add_sub_cancel_left]
  rfl

theorem difference_eq (β : ℝ) (hc : IsCutoff c) (h : x ≠ y) (U : GaugeField (N*2)) :
    law β c (insertion x α y ρ σ t β (wilsonFamily N β hc)) U =
      law β c (observed x α y ρ σ t β (wilsonFamily N β hc)) U + difference x α y ρ σ t β c U := by
  have o := funext (original_order x α y ρ σ t β (wilsonFamily N β hc))
  unfold insertion difference
  rw [o, law_sub, law_sub, raw_shift_zero x α y ρ σ t β hc h,
    ← force_eq x α y ρ σ t β hc h]
  abel

end
end TargetWardResponse

#print axioms TargetWardResponse.forceCentered
#print axioms TargetWardResponse.insertion
#print axioms TargetWardResponse.gaugePart
#print axioms TargetWardResponse.difference
#print axioms TargetWardResponse.force_eq
#print axioms TargetWardResponse.difference_eq
