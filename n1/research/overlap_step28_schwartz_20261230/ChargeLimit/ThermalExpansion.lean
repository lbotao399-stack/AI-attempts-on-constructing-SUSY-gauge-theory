import ChargeLimit.ThermalHalf
import ChargeLimit.ThermalVariation

/-! Data for a translated integral. The first-order averages are taken over the unperturbed anchored fiber. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

structure Expansion (N : ℕ+) (c : SU2 → ℝ) extends Phase N where
  q : Mark N
  j : Space N → ℝ
  h : Mark N
  cutoff : Joint q
  first : Continuous j
  remainder : Joint h
  sign : ∀ t F, 0 ≤ q t F
  taylor : ∀ t F, q t F = prefactor c 1 F + t*j F + t^2 * h t F
  cancel_q : ∀ β, mean β c j = 0
  cancel_a : ∀ β, mean β c (fun F => prefactor c 1 F * l F) = 0

def size (β t : ℝ) := β * t^2

lemma size_nn (hb : 0 < β) (t : ℝ) : 0 ≤ size β t := mul_nonneg hb.le (sq_nonneg t)

namespace Expansion
variable (D : Expansion N c)

def increment (β t : ℝ) (F : Space N) := -β * D.change t F

def mass (β t : ℝ) := mean β c (D.q t)

def linearized (β t : ℝ) := mean β c (fun F => D.q t F * (1 + D.increment β t F))

def relative (β t : ℝ) := mean β c (fun F => D.q t F * Real.exp (D.increment β t F))

lemma initial : D.q 0 = prefactor c (1 : GaugeField N) := by
  funext F
  simp [D.taylor]

lemma inc_cont (β t : ℝ) : Continuous (D.increment β t) :=
  continuous_const.mul (D.cont.slice t)

lemma lin_cont (β t : ℝ) : Continuous (fun F => D.q t F * (1 + D.increment β t F)) :=
  (D.cutoff.slice t).mul (continuous_const.add (D.inc_cont β t))

lemma rel_cont (β t : ℝ) : Continuous (fun F => D.q t F * Real.exp (D.increment β t F)) :=
  (D.cutoff.slice t).mul (D.inc_cont β t).rexp

lemma mass_limit (hc : IsCutoff c) :
    Tendsto (fun p : ℝ × ℝ => D.mass p.1 p.2) both (𝓝 1) := by
  have h := D.cutoff.mean_limit hc
  rwa [D.initial,div_self (Laplace.pre_pos hc N).ne'] at h

end Expansion

end ChargeLimit.Thermal
