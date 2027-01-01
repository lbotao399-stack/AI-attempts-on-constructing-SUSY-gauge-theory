import ChargeLimit.SignedRatio
import ChargeLimit.ModeProbe

/-! A concrete one-letter external field realizes every coefficient probe under the signed Berezin integral. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Matrix
open Dispersion (probe)

def matrix (V : GaugeField N) := onSpin chargeConj * overlap (opposite N) V

def external (u : Component N → ℂ) (V : GaugeField N) :=
  ∑ p, u p • Center.row (matrix V) p

lemma parts (h : Regular V) (p : Component N) (X : Grassmann N) :
    berezinOn (Push.G (opposite N) V * (X * Center.row (matrix V) p)) =
      berezinOn (Push.G (opposite N) V * Paper.deriv p X) := by
  let M := matrix V
  have cen : ∀ y : Grassmann N, gaussianOn M*y = y*gaussianOn M :=
    fun y => (Subalgebra.mem_center_iff.mp (exp_central (form_even M)) y).symm
  have hs : Mᵀ = -M := charge_overlap _ _ h
  have hd := berezin_deriv p (X*gaussianOn M)
  rw [passes_gaussian,deriv_gaussian,map_add,← cen (Paper.deriv _ _),← mul_assoc,
    ← cen,mul_assoc,Center.slope hs,mul_neg,mul_neg,map_neg] at hd
  exact neg_add_eq_zero.mp hd

lemma test_row (h : Regular V) (hn : vacuum V ≠ 0) (p q : Component N) :
    test V (Center.row (matrix V) p) (gluino q) = if p = q then 1 else 0 := by
  rw [test,LinearMap.smul_apply,smul_eq_mul,frame_apply,parts h,Adapter.entry]
  split
  · rw [mul_one]
    exact inv_mul_cancel₀ hn
  rw [mul_zero,map_zero,mul_zero]

def externalMap (V : GaugeField N) (X : Grassmann N) : Grassmann N →ₗ[ℂ] ℂ :=
  (vacuum V)⁻¹ • (berezinOn.comp ((LinearMap.mulLeft ℂ (Push.G (opposite N) V)).comp
    (LinearMap.mulLeft ℂ X)))

lemma map_eq (V : GaugeField N) (X B : Grassmann N) :
    externalMap V X B = test V B X := rfl

theorem letter (h : Regular V) (hn : vacuum V ≠ 0) (u : Component N → ℂ) (q : Component N) :
    test V (external u V) (gluino q) = probe u (gluino q) := by
  rw [← map_eq,external,map_sum,Dispersion.probe_letter]
  simp [map_smul,map_eq,test_row h hn]

end Signed

end ChargeLimit.Thermal
