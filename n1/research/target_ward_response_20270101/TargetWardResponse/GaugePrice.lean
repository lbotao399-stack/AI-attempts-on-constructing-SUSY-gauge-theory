import TargetWardResponse.Defect

/-! Absolute bound on the forward force correction with Q computed on this same doubled lattice. -/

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

def forceCost (m : ℕ) (q : ℝ) := 12 * (amplitude * rate^m * √3 * √(1 + 2 * q))

theorem force_mono (m : ℕ) : Monotone (forceCost m) := by
  have ha := amp_pos
  have hr := rate_pos
  intro u v h
  unfold forceCost
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith)) (by positivity)) (by norm_num)

theorem gauge_finite (β : ℝ) (hc : IsCutoff c) :
    Integrable (gaugePart x α y ρ σ t β c) (gaugeMeasure (N*2)) :=
  contract_integrable α (fun μ a s => signedValue (x,μ) a (x,s,a) y ρ σ t β c)
    (fun _ _ _ => single_integrable y ρ σ t _ _ _ β hc)

theorem gauge_reading (β : ℝ) (hc : IsCutoff c) :
    (∫ U, gaugePart x α y ρ σ t β c U ∂gaugeMeasure (N*2)) =
      contract α (fun μ a s => expectation β c (signedPair (x,μ) a (x,s,a) y ρ σ t)) := by
  unfold gaugePart
  rw [contract_integral α (fun μ a s => signedValue (x,μ) a (x,s,a) y ρ σ t β c)
      (fun _ _ _ => single_integrable y ρ σ t _ _ _ β hc)]
  exact contract_congr α (fun _ _ _ => reading_law β c _)

theorem gauge_absolute (β : ℝ) (hc : IsCutoff c) (h : OnSupport N c) (m : ℕ)
    (d : 1 + m * 2 < separation y x) :
    (∫ U, ‖gaugePart x α y ρ σ t β c U‖ ∂gaugeMeasure (N*2)) ≤
      forceCost m ‖actualCenterSecond N β c‖ :=
  contract_absolute α (fun μ a s => signedValue (x,μ) a (x,s,a) y ρ σ t β c)
    (fun _ _ _ => single_integrable y ρ σ t _ _ _ β hc)
    (fun μ a s => (pair_bound (x,μ) a (x,s,a) y ρ σ t β hc h m (.inl d)).2.1)

end
end TargetWardResponse

#print axioms TargetWardResponse.forceCost
#print axioms TargetWardResponse.force_mono
#print axioms TargetWardResponse.gauge_finite
#print axioms TargetWardResponse.gauge_reading
#print axioms TargetWardResponse.gauge_absolute
