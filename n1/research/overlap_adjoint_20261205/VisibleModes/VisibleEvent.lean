import VisibleModes.VisibleFinite

/-! All observer choices share the same event of nonzero signed
low value. Each hit produces one list with nonzero coefficient. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
local notation "R" => s.reference
local notation "a₀" => s.reference.spacing
local notation "μ" => PositiveHistory.sea s.reference Y.draw.law Y.draw.links s.mass

theorem visible_empty [NeZero n] (U : s.reference.gaugeConfig)
    (X : Matrix (Fin n) s.reference.slots ℂ) :
    visible_read s U X ∅ = 0 := by
  have h : List.ofFn (id : Fin n → Fin n) ≠ [] := by
    intro e
    have a := congrArg List.length e
    rw [List.length_ofFn,List.length_nil] at a
    exact NeZero.ne n a
  obtain ⟨i,l,e⟩ := List.exists_cons_of_ne_nil h
  rw [visible_read,e,sea_contract_cons]
  simp

theorem VisibleFamily.some_read (b : ℝ) (ω : Ω) (h : ω ∈ Y.hit b) :
    ∃ i, Y.coeff i ω ≠ 0 ∧ visible_low s (Y.draw.links ω) (Y.rows i ω) b ≠ 0 := by
  by_contra! none
  apply h
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases z : Y.coeff i ω = 0
  · rw [z,zero_mul]
  · rw [none i z,mul_zero]

theorem VisibleFamily.admitted [NeZero n] (b : ℝ) (ω : Ω) (h : ω ∈ Y.hit b) :
    gaugeDensity s.reference.beta (Y.draw.links ω) ≠ 0 := by
  obtain ⟨i,_,hi⟩ := Y.some_read b ω h
  intro z
  apply hi
  rw [visible_low,off_heights R z,Finset.filter_empty,visible_empty]

variable {P : ℝ} (hr : 0 < s.rho) (hp : Y.budget P)
include hr hp

theorem VisibleFamily.hit_mass (b : ℝ) :
    ‖∫ ω, Y.source ω ∂μ‖ - (∫ ω, ‖Y.source ω - Y.low b ω‖ ∂μ) ≤
      ∫ ω in Y.hit b, Y.weight ω ∂μ := by
  have i := Y.finite_source hr hp
  refine (visible_mass μ Y.source (Y.low b) i (Y.finite_low hr hp b)
    (Y.hit_borel b) (fun _ h => h)).trans ?_
  exact integral_mono i.norm.integrableOn (Y.finite_weight hr hp).integrableOn Y.dominates

theorem VisibleFamily.hit_probability (b : ℝ) :
    ‖∫ ω, Y.low b ω ∂μ‖ ≤ (μ).real (Y.hit b) * visible_price n P s.rho := by
  letI := Y.draw.weighted s.mass (residual_mass_pos s hr)
  exact visible_probability μ (Y.low b) (Y.finite_low hr hp b)
    (Y.hit_borel b) (fun _ h => h) (Y.max_low hr hp b)

theorem VisibleFamily.hit_signed (b : ℝ) :
    ‖∫ ω, Y.source ω ∂μ‖ - ‖∫ ω, (Y.source ω - Y.low b ω) ∂μ‖ ≤
      (μ).real (Y.hit b) * visible_price n P s.rho :=
  (visible_signed μ Y.source (Y.low b) (Y.finite_source hr hp)
    (Y.finite_low hr hp b)).trans (Y.hit_probability hr hp b)

#print axioms XuGap.visible_empty
#print axioms XuGap.VisibleFamily.some_read
#print axioms XuGap.VisibleFamily.admitted
#print axioms XuGap.VisibleFamily.hit_mass
#print axioms XuGap.VisibleFamily.hit_probability
#print axioms XuGap.VisibleFamily.hit_signed
end XuGap
