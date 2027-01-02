import Su2Construction.BinaryClasses
import Su2Construction.ExactFlux

/-! The sign on a general flux class is equivalent to the sign on its
two-seam representative. The zero class is proved outright. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable {n : ℕ} [NeZero n]

theorem zero_class (B : Site n → Fin 4 → Fin 4 → ZMod 2) (hb : closedBackground B) :
    sixPeriods B = 0 ↔ ∃ η, coboundary η = B := by
  have hc : closedBackground (0 : Site n → Fin 4 → Fin 4 → ZMod 2) := by
    simp [closedBackground]
  have h := six_iff 0 B hc hb
  have e : sixPeriods (0 : Site n → Fin 4 → Fin 4 → ZMod 2) = 0 := by
    funext i; simp [sixPeriods,period]
  simpa only [e,zero_add,eq_comm (a := sixPeriods B)] using h

theorem normalized_sheet (B : Site n → Fin 4 → Fin 4 → ZMod 2) (hb : closedBackground B) :
    ∃ η, B + coboundary η = sheet n (alternatingPeriods (sixPeriods B)) := by
  rw [recover_period B hb]
  exact normal_form B hb

theorem lift_support (B : Site n → Fin 4 → Fin 4 → ZMod 2) (η : Link n → ZMod 2) (β : ℝ)
    (U : Config n) (h : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    centerLift η * U ∈ closure {V | backgroundWeight β (B + coboundary η) V ≠ 0} := by
  refine map_mem_closure (continuous_mul_left _) h ?_
  intro V hv
  simpa only [Set.mem_setOf_eq,lift_weight] using hv

variable (r : FixedRegulator)

theorem lift_index (η : Link r.geometry.n → ZMod 2) (U : r.gaugeConfig) :
    indexValue r (centerLift η * U) = indexValue r U ∧
    modeCount r (centerLift η * U) = modeCount r U := by
  have he : r.actualD (centerLift η * U) = r.actualD U := by
    rw [fixed_massless_literal,fixed_massless_literal,lift_overlap]
  unfold indexValue plusModes minusModes modeCount
  rw [he]
  exact ⟨rfl,rfl⟩

theorem trivial_flux (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2)
    (hb : closedBackground B) (hz : sixPeriods B = 0)
    (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) :
    (4:ℤ) ∣ indexValue r U ∧ (4:ℕ) ∣ modeCount r U ∧
    ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1 ∧
    Complex.I ^ modeCount r U = (-1:ℂ) ^ (fluxParity B 0).val := by
  obtain ⟨η,rfl⟩ := (zero_class B hb).mp hz
  obtain ⟨a,b,c⟩ := exact_index r η U ha
  exact ⟨a,b,c,by simp [exact_sign r η U ha,fluxParity,exact_period]⟩

theorem reduce_flux :
    (∀ B, closedBackground B → ∀ U : r.gaugeConfig,
      U ∈ closure {V | backgroundWeight r.beta B V ≠ 0} →
      Complex.I ^ modeCount r U = (-1:ℂ) ^ (fluxParity B 0).val) ↔
    (∀ p : Plane → ZMod 2, p ≠ 0 → ∀ U : r.gaugeConfig,
      U ∈ closure {V | backgroundWeight r.beta (sheet r.geometry.n (alternatingPeriods p)) V ≠ 0} →
      Complex.I ^ modeCount r U =
        (-1:ℂ) ^ (fluxParity (sheet r.geometry.n (alternatingPeriods p)) 0).val) := by
  refine ⟨fun h p _ => h _ (sheet_closed p),?_⟩
  intro h B hb U hu
  by_cases hz : sixPeriods B = 0
  · exact (trivial_flux r B hb hz U hu).2.2.2
  obtain ⟨η,e⟩ := normalized_sheet B hb
  have hv := lift_support B η r.beta U hu
  rw [e] at hv
  have t := h (sixPeriods B) hz (centerLift η * U) hv
  rwa [← e,shift_parity,(lift_index r η U).2] at t

end XuGap.Su2Construction
end
