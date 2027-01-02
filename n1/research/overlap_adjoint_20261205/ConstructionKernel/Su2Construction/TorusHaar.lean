import Mathlib.MeasureTheory.Group.Integral
import Su2Construction.TorusMove
import XuGap.ActualU1GaugeAdmissionU01

/-! Adapted from n1/research/lattice_moves_20261230/LatticeMove/HaarFlip.lean
at 7b56eecdfacc9c327b71d1d26bb0ee3ee80b19ae (Hope7Happiness,
Claude Opus 5.6). Only the finite identities are needed. This file
does not import any reconstruction or mass-gap theorem. -/
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
noncomputable section
namespace XuGap.Su2Construction.Torus

set_option maxHeartbeats 1500000

instance haar_right : gaugeHaar.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have m : Measurable fun u : SU2 => u * g := (continuous_mul_right g).measurable
    haveI : IsProbabilityMeasure (gaugeHaar.map (· * g)) := isProbabilityMeasure_map m.aemeasurable
    haveI : (gaugeHaar.map (· * g)).IsMulLeftInvariant := ⟨fun h => by
      rw [Measure.map_map (measurable_const_mul h) m]
      have : (fun u : SU2 => h * u) ∘ (fun u => u * g) = (fun u => u * g) ∘ fun u => h * u := by
        funext u; simp [mul_assoc]
      rw [this, ← Measure.map_map m (measurable_const_mul h), map_mul_left_eq_self]⟩
    exact XuGap.ActualSU2HaarU01.haar_unique _

instance haar_inv : gaugeHaar.IsInvInvariant where
  inv_eq_self := by
    haveI : IsProbabilityMeasure gaugeHaar.inv := isProbabilityMeasure_map measurable_inv.aemeasurable
    exact XuGap.ActualSU2HaarU01.haar_unique _

open XuGap.ActualU1GaugeAdmissionU01 (fund_inv fund_mul)

theorem trace_inv (u : SU2) : traceReal (fundamental u⁻¹) = traceReal (fundamental u) := by
  rw [fund_inv, traceReal, traceReal, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

theorem trace_conj (g u : SU2) : traceReal (fundamental (g * u * g⁻¹)) = traceReal (fundamental u) := by
  unfold traceReal
  rw [fund_mul, Matrix.trace_mul_comm, ← fund_mul, inv_mul_cancel_left]

def bump (u : SU2) : ℝ := cutoffBump (fundamental u)

theorem collar_eq (u : SU2) : collar (fundamental u) = ∫ v, bump v * bump (u⁻¹ * v) ∂gaugeHaar := by
  simp only [collar, bump, fund_mul, fund_inv]

theorem collar_inv (u : SU2) : collar (fundamental u⁻¹) = collar (fundamental u) := by
  rw [collar_eq, collar_eq, ← integral_mul_left_eq_self (fun v => bump v * bump (u⁻¹⁻¹ * v)) u⁻¹]
  congr 1
  funext v
  rw [inv_inv, mul_inv_cancel_left, mul_comm]

theorem collar_conj (g u : SU2) : collar (fundamental (g * u * g⁻¹)) = collar (fundamental u) := by
  rw [collar_eq, collar_eq, ← integral_mul_left_eq_self (fun v => bump v * bump ((g * u * g⁻¹)⁻¹ * v)) g,
    ← integral_mul_right_eq_self (fun v => bump (g * v) * bump ((g * u * g⁻¹)⁻¹ * (g * v))) g⁻¹]
  congr 1
  funext v
  have e : (g * u * g⁻¹)⁻¹ * (g * (v * g⁻¹)) = g * (u⁻¹ * v) * g⁻¹ := by group
  rw [e, ← mul_assoc]
  simp only [bump, cutoffBump, trace_conj]

theorem weight_inv (β : ℝ) (u : SU2) : plaquetteWeight β (fundamental u⁻¹) = plaquetteWeight β (fundamental u) := by
  rw [plaquetteWeight, plaquetteWeight, trace_inv, collar_inv]

theorem weight_conj (β : ℝ) (g u : SU2) :
    plaquetteWeight β (fundamental (g * u * g⁻¹)) = plaquetteWeight β (fundamental u) := by
  rw [plaquetteWeight, plaquetteWeight, trace_conj, collar_conj]

variable {n : ℕ} [NeZero n]

/-- The plaquette as a group element. -/
def plaq (U : Config n) (x : Site n) (μ ν : Fin 4) : SU2 :=
  U (x, μ) * U (advance x μ, ν) * (U (advance x ν, μ))⁻¹ * (U (x, ν))⁻¹

theorem plaquette_eq (U : Config n) (x : Site n) (μ ν : Fin 4) : plaquette U x μ ν = fundamental (plaq U x μ ν) := by
  simp only [plaquette, plaq, fund_mul, fund_inv]

theorem plaq_swap (U : Config n) (x : Site n) (μ ν : Fin 4) : plaq U x ν μ = (plaq U x μ ν)⁻¹ := by
  simp only [plaq]; group

/-- Inversion of the links in one direction keeps the product Haar measure. -/
theorem integral_flip (μ : Fin 4) (F : Config n → ℂ) :
    ∫ U, F (fun l => if l.2 = μ then (U l)⁻¹ else U l) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  let e : Link n → SU2 ≃ᵐ SU2 := fun l => if l.2 = μ then MeasurableEquiv.inv SU2 else MeasurableEquiv.refl SU2
  have h : MeasurePreserving (MeasurableEquiv.piCongrRight e) (linkMeasure n) (linkMeasure n) := by
    refine measurePreserving_pi _ _ fun l => ?_
    simp only [e]
    split
    · exact Measure.measurePreserving_inv gaugeHaar
    · exact MeasurePreserving.id _
  rw [← h.integral_comp' (g := F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg F ?_)
  funext l
  change _ = e l (U l)
  simp only [e]
  split <;> rfl

end XuGap.Su2Construction.Torus
