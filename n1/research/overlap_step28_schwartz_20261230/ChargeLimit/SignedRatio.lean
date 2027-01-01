import ChargeLimit.SignedPush
import ChargeLimit.SignedVacuum

/-! The conditional ratio with the original signed denominator, and its exact reduction without a pointwise inverse in the numerator. -/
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

variable {O : Equation.Mark N}

def partitionC (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :=
  berezinOn (Push.F (opposite N) (wilsonFamily N β hc) (fun _ => 1) V)

def test (V : GaugeField N) (B : Grassmann N) :=
  (vacuum V)⁻¹ • frame V B

def ratio (β : ℝ) (hc : IsCutoff c) (O : Equation.Mark N) (B : Grassmann N) (V : GaugeField N) :=
  berezinOn (Push.F (opposite N) (wilsonFamily N β hc) (fun U => O U * B) V) / partitionC β hc V

theorem partition_eq (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    partitionC β hc V = (TreeHaar.density β c V:ℂ) * vacuum V := by
  have hi : TreeHaar.Invariant (fun _ : GaugeField (N*2) => (1:Grassmann N)) := fun _ => rfl
  have h := pair (Equation.weight_tame (wilsonFamily N β hc) (tame_const 1)) hi V 1
  rw [unit_read,frame_apply,one_mul,mul_one] at h
  exact h

theorem partition_ne (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ β, partitionC β hc (P t) ≠ 0 := by
  filter_upwards [Model.positive hc k,vac_ne hc k] with t hg hv β
  rw [partition_eq]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hg β).ne') hv

theorem reduce (hc : IsCutoff c) (h : Tame (Equation.weight (wilsonFamily N β hc) O))
    (hi : TreeHaar.Invariant O) (B : Grassmann N) (V : GaugeField N) :
    ratio β hc O B V = averageC β c (fun U => test V B (O U)) V := by
  rw [ratio,pair h hi,partition_eq,Model.averageC]
  have he (φ : Grassmann N →ₗ[ℂ] ℂ) :
      φ (Push.W (wilsonFamily N β hc) O V) =
      ∫ F, Model.product β c (fun U => φ (O U)) V F ∂law (Free N) := by
    rw [Push.W,TreeHaar.fixed_mean h (hi.weight _) V]
    simp only [Equation.weight,map_smul,smul_eq_mul,Model.product]
    rfl
  rw [← he,test,LinearMap.smul_apply,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Signed

end ChargeLimit.Thermal
