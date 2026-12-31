import ChargeLimit.WardTwist
import ChargeLimit.CurrentCovariance
import ChargeLimit.WardForm

/-! Explicit Wick conversion for both terms of the target
supercurrent. A single overall i is harmless in a zero equation. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent)
open Physical.Frames (coefficient block kernel expand)
variable {z y : ℂ} {α : Fin 4}
open Matrix

def lorentzRows (z y : ℂ) : Coefficients :=
  fun μ α b => I * Physical.Frames.coefficient z y μ α b

def euclideanRows (z y : ℂ) (μ α : Fin 4) : Paper.Field → ℂ
  | .bilinear _ => 0
  | .strength ρ σ s => block z y (gamma ρ) (gamma σ) (gamma μ) α s

def clock (μ : Fin 4) : ℂ := if μ = 3 then -I else 1

lemma gamma_change (μ : Fin 4) :
    diracGamma μ = (I * clock μ) • gamma μ := by
  by_cases h : μ = 3 <;> simp [diracGamma,clock,h]

lemma clock_time (μ : Fin 4) : time μ * clock μ = 1 := by
  by_cases h : μ = 3 <;> simp [time,clock,h]

lemma time_product (ρ σ : Fin 4) (s : Fin 4) :
    timeFactor (.strength ρ σ s) = clock ρ * clock σ := rfl

theorem wick_current (z y : ℂ) : wickRows (lorentzRows z y) = euclideanRows z y := by
  funext μ α b
  cases b with
  | bilinear u => simp [wickRows,lorentzRows,Physical.Frames.coefficient,euclideanRows]
  | strength ρ σ s =>
    have ht := time_ne (.strength ρ σ s)
    rw [time_product] at ht
    simp only [wickRows,lorentzRows,Physical.Frames.coefficient,euclideanRows,
      Physical.Frames.kernel,block,time_product,gamma_change,
      smul_mul_assoc,mul_smul_comm,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have hi : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide,pow_mul,I_sq]; norm_num
    rw [div_mul_eq_mul_div,div_eq_iff ht]
    linear_combination
      (time μ * clock μ * (clock ρ * clock σ) *
        (z * (gamma ρ * gamma σ * gamma μ) α s + y * (gamma μ * gamma ρ * gamma σ) α s)) * hi +
      (clock ρ * clock σ * (z * (gamma ρ * gamma σ * gamma μ) α s +
        y * (gamma μ * gamma ρ * gamma σ) α s)) * clock_time μ

end ChargeLimit.LatticeWard
