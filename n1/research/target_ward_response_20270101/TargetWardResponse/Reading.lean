import TargetWardResponse.GaugePrice

/-! Exact centered response at separated sites. Only the difference to the raw response is absolutely small. -/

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

local notation "ν" => gaugeMeasure (N*2)

theorem exact_reading (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : 1 + m * 2 < separation y x) :
    Integrable (law β c (insertion x α y ρ σ t β (wilsonFamily N β hc))) ν ∧
    expectation β c (insertion x α y ρ σ t β (wilsonFamily N β hc)) =
      ∫ U, difference x α y ρ σ t β c U ∂ν := by
  have h := (sites x 0 y m d).1
  have k := raw_vanishes x α y ρ σ t β hc h
  have q : Integrable (difference x α y ρ σ t β c) ν :=
    (gauge_finite x α y ρ σ t β hc).sub (shift_bound x α y ρ σ t β hc m d).1
  rw [← reading_law, funext (difference_eq x α y ρ σ t β hc h)]
  refine ⟨k.1.add q, ?_⟩
  rw [integral_add k.1 q, k.2, zero_add]

theorem signed (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : 1 + m * 2 < separation y x) :
    expectation β c (insertion x α y ρ σ t β (wilsonFamily N β hc)) =
      contract α (fun μ a s => expectation β c (signedPair (x,μ) a (x,s,a) y ρ σ t)) -
      expectation β c (shiftCentered x α y ρ σ t β) := by
  rw [(exact_reading x α y ρ σ t β hc m d).2]
  unfold difference
  rw [integral_sub (gauge_finite x α y ρ σ t β hc) (shift_bound x α y ρ σ t β hc m d).1,
    gauge_reading x α y ρ σ t β hc, reading_law]

theorem add_shift (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : 1 + m * 2 < separation y x)
    {b : ℝ} (hb : (∫ U, ‖gaugePart x α y ρ σ t β c U‖ ∂ν) ≤ b) :
    (∫ U, ‖difference x α y ρ σ t β c U‖ ∂ν) ≤ b + shiftCost β m ∧
    ‖expectation β c (insertion x α y ρ σ t β (wilsonFamily N β hc))‖ ≤ b + shiftCost β m := by
  have p := gauge_finite x α y ρ σ t β hc
  have q := shift_bound x α y ρ σ t β hc m d
  have u := integral_mono (p.sub q.1).norm (p.norm.add q.1.norm) fun U =>
    norm_sub_le (gaugePart x α y ρ σ t β c U) (law β c (shiftCentered x α y ρ σ t β) U)
  simp only [Pi.add_apply] at u
  rw [integral_add p.norm q.1.norm] at u
  have v := u.trans (add_le_add hb q.2)
  rw [(exact_reading x α y ρ σ t β hc m d).2]
  exact ⟨v, (norm_integral_le_integral_norm _).trans v⟩

theorem response_bound (β : ℝ) (hc : IsCutoff c) (h : OnSupport N c) (m : ℕ)
    (d : 1 + m * 2 < separation y x) :
    (∫ U, ‖difference x α y ρ σ t β c U‖ ∂ν) ≤
        forceCost m ‖actualCenterSecond N β c‖ + shiftCost β m ∧
    ‖expectation β c (insertion x α y ρ σ t β (wilsonFamily N β hc))‖ ≤
        forceCost m ‖actualCenterSecond N β c‖ + shiftCost β m :=
  add_shift x α y ρ σ t β hc m d (gauge_absolute x α y ρ σ t β hc h m d)

end
end TargetWardResponse

#print axioms TargetWardResponse.exact_reading
#print axioms TargetWardResponse.signed
#print axioms TargetWardResponse.add_shift
#print axioms TargetWardResponse.response_bound
