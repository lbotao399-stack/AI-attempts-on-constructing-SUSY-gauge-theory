import ResidualLaw.SeaSupport
import ResidualLaw.SeaSample
import ResidualLaw.SeaInnerScale

/-! Absolute value on the union of inner opposite events. The
qualifying position may vary within a cell and the weight can
depend on all the other heights. No row moments are used. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
open OriginalMeasure.Occupied hiding heights
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
    {s : ActualU1ResidualStage} {d : ℕ} {L θ : ℝ}

variable (C : SeaSample s d Ω τ)
local notation "ν" => sea s.reference C.draw.law C.draw.links s.mass


structure SeaSample.Inner (P κ : ℝ) : Prop where
  pos : 0 ≤ P
  rows : ∀ ω, gaugeDensity s.reference.beta (C.draw.links ω) ≠ 0 → ∀ j,
    rowSize (C.z ω j) ≤ Real.sqrt s.reference.spacing * P
  weight : ∀ ω, gaugeDensity s.reference.beta (C.draw.links ω) ≠ 0 →
    ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (C.draw.links ω)),
      ‖C.w p ω f‖ ≤ P
  support : ∀ ω, gaugeDensity s.reference.beta (C.draw.links ω) ≠ 0 →
    ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (C.draw.links ω)),
      C.w p ω f ≠ 0 → ∃ i, sea_opposite_line C.z p ω i ∧ f i ≤ s.reference.spacing*κ

def sea_inner_rate (d : ℕ) (P κ ρ : ℝ) :=
  ((plans d).card:ℝ) * (P * ((d:ℝ) * (κ * (P^2 / ρ^2)) * (P^2 / ρ)^(d-1)))

theorem SeaSample.inner_bound {P κ : ℝ} (hr : 0 < s.rho) (hk : 0 ≤ κ)
    (h : C.Inner P κ) (ω : Ω) (had : gaugeDensity s.reference.beta (C.draw.links ω) ≠ 0) :
    C.value ω ≤ sea_inner_rate d P κ s.rho := by
  let x := flagged s C.draw.links d C.z C.k
  let H := heights (C.draw.links ω)
  let E := κ * (P^2 / s.rho^2)
  let B := P^2 / s.rho
  have he : 0 ≤ E := by unfold E; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ b ∈ C.t ω, ∑ p ∈ plans d,
        ‖∑ f ∈ Fintype.piFinset (fun _ : Fin d => H) with C.cell p ω f = b,
          C.w p ω f * (∏ i, x p ω i (f i))‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _p ∈ plans d, P * ((d:ℝ) * E * B^(d-1)) := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      refine sea_supported_resolution H (C.t ω) (C.cell p ω) (C.w p ω) (x p ω)
        (s.reference.spacing*κ) (sea_opposite_line C.z p ω) h.pos he hb
        (C.cover ω had p hp) (h.weight ω had p hp) (h.support ω had p hp)
        (sea_scaled_cap C.draw C.z C.k hr ω had (h.rows ω had) p) ?_
      intro i ho
      refine (sea_inner_line C.draw C.z C.k hr hk ω had (h.rows ω had) p i ho).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hk (sub_le_self _ (residual_mass_nonneg s))) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

theorem SeaSample.inner_integral {P κ : ℝ} (hd : 0 < d) (hr : 0 < s.rho) (hk : 0 ≤ κ)
    (h : C.Inner P κ) :
    Integrable C.value ν ∧ (∫ ω, C.value ω ∂ν) ≤ sea_inner_rate d P κ s.rho := by
  letI := C.draw.weighted s.mass (residual_mass_pos s hr)
  have e : ∀ᵐ ω ∂ν, C.value ω ≤ sea_inner_rate d P κ s.rho := by
    filter_upwards [stage_admitted s C.draw.law C.draw.links C.draw.measurable] with ω had
    exact C.inner_bound hr hk h ω had
  have i : Integrable C.value ν := by
    refine (integrable_const (sea_inner_rate d P κ s.rho)).mono' (C.borel hd) ?_
    filter_upwards [e] with ω hω
    rwa [Real.norm_of_nonneg (C.nonneg ω)]
  exact ⟨i,by simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono_ae i (integrable_const _) e⟩

#print axioms XuGap.SeaSample.Inner
#print axioms XuGap.sea_inner_rate
#print axioms XuGap.SeaSample.inner_bound
#print axioms XuGap.SeaSample.inner_integral
end XuGap
