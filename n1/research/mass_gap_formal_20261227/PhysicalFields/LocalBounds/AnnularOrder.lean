import LocalBounds.MeanPoint
import LocalBounds.OddPower

/-!
# From annular estimates to the full low-energy order

The input constant is chosen before the energy and relative width.
The shell is the difference of the original low passes at scales 1 and 4.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

open UniformGradient

theorem Compose.annular_test (m : Motion s) (U : OpH)
    (he : 0 < e) (hr : 0 < r) :
    operatorTest m e (atScale UniformGradient.shell e r) U =
      BoostCover.low (bandAction (m.tr e)) unitCut U (1/(e*r)) -
      BoostCover.low (bandAction (m.tr e)) unitCut U (4/(e*r)) := by
  have eq := UniformGradient.annulus ((m.tr e).differentiable U).continuous
    ((m.tr e).bound U) (mul_pos he hr)
  have test : atScale UniformGradient.shell e r =
      dilate UniformGradient.shell (e*r)⁻¹ (inv_ne_zero (mul_pos he hr).ne') := by
    unfold atScale
    congr 1
    rw [ratio_eq he hr]
  rw [test]
  exact eq

theorem Compose.annular_power (g : Generators m) {A : Point s} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hz : ∀ e, 0 < e → coneZero (m.tr e) (A.block e))
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale UniformGradient.shell e ρ) (A.block e)‖ ≤
        K * e^Δ * Real.sqrt ρ) :
    singlePower A Δ := by
  obtain ⟨K,hK,bound⟩ := h
  obtain ⟨b,hb,habs⟩ := band_absorb g
  refine cone_dyadic hb habs hΔ hz (C := K*Real.sqrt b) (by positivity) ?_
  intro e he n
  let ρ := b * ((1:ℝ)/4)^n
  have hp : 0 < ρ := by unfold ρ; positivity
  have hh := bound e he ρ hp
  have ha := he.1
  have h₁ : 1/(e*ρ) = (e*b)⁻¹ * 4^n := by
    simp only [ρ,one_div,mul_inv,inv_pow,inv_inv]
    ring
  have h₂ : 4/(e*ρ) = (e*b)⁻¹ * 4^(n+1) := by
    rw [show 4/(e*ρ) = 4 * (1/(e*ρ)) by ring,h₁,pow_succ]
    ring
  have hw : Real.sqrt ρ = Real.sqrt b * ((1:ℝ)/2)^n := by
    unfold ρ
    rw [Real.sqrt_mul hb.le,show (1:ℝ)/4 = (1/2)^2 by norm_num,← pow_mul,mul_comm 2 n,
      pow_mul,Real.sqrt_sq (by positivity)]
  rw [annular_test m _ ha hp,h₁,h₂,hw] at hh
  exact hh.trans_eq (by ring)

theorem Compose.centered_order (g : Generators m) (cyclic : F.HilbertCyclic)
    (p : Packet) (ha : F.parity a = false) (hz : (F.point a).form s.Ω s.Ω = 0)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale UniformGradient.shell e ρ) ((F.point a).block e)‖ ≤
        K * e^Δ * Real.sqrt ρ) :
    singlePower (F.point a) Δ :=
  annular_power g hΔ (mean_point g cyclic p ha hz) h

#print axioms XuGap.Compose.annular_test
#print axioms XuGap.Compose.annular_power
#print axioms XuGap.Compose.centered_order
end XuGap
