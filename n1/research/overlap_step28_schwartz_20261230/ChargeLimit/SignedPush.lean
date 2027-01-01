import ChargeLimit.IntegratedRows

/-! Exact factorization of a Berezin insertion on the original product fiber, requiring only weighted tameness. -/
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

variable {O : Equation.Mark N} {w : Weight N}

def frame (V : GaugeField N) (B : Grassmann N) : Grassmann N →ₗ[ℂ] ℂ :=
  berezinOn.comp ((LinearMap.mulLeft ℂ (Push.G (opposite N) V)).comp (LinearMap.mulRight ℂ B))

lemma frame_apply (V : GaugeField N) (B X : Grassmann N) :
    frame V B X = berezinOn (Push.G (opposite N) V * (X * B)) := rfl

lemma raw_ok (h : Tame (Equation.weight w O)) (B : Grassmann N) :
    Tame (Equation.raw (opposite N) w (fun U => O U * B)) := by
  have hg := tame_gaussian (masked_entry (form_continuous (opposite N)))
  have he : Equation.raw (opposite N) w (fun U => O U * B) =
      fun U => gaussianOn (masked (pairForm (opposite N)) U) * (Equation.weight w O U * B) := by
    funext U
    rw [Equation.raw_eq,Equation.weight,smul_mul_assoc,mul_smul_comm]
  rw [he]
  exact hg.mul (h.mul (tame_const B))

theorem pair (h : Tame (Equation.weight w O)) (hi : TreeHaar.Invariant O)
    (V : GaugeField N) (B : Grassmann N) :
    berezinOn (Push.F (opposite N) w (fun U => O U * B) V) =
      frame V B (Push.W w O V) := by
  have he : TreeHaar.Invariant (fun U => O U * B) := fun U => congrArg (· * B) (hi U)
  rw [Push.F,Push.W,TreeHaar.fixed_mean (raw_ok h B) (he.raw _ _) V,
    TreeHaar.fixed_mean h (hi.weight w) V]
  refine integral_congr_ae (Eventually.of_forall fun F => ?_)
  simp only [frame_apply,Equation.raw,Equation.weight,pairForm,TreeHaar.product,Push.G,
    smul_mul_assoc,mul_smul_comm]

theorem unit_read (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    φ (Push.W (wilsonFamily N β hc) (fun _ => 1) V) =
      (TreeHaar.density β c V : ℂ) * φ 1 := by
  have hi : TreeHaar.Invariant (fun _ : GaugeField (N*2) => (1:Grassmann N)) := fun _ => rfl
  rw [TreeHaar.value (tame_const _) hi]
  simp only [Equation.weight,map_smul,smul_eq_mul,integral_mul_const,
    integral_complex_ofReal,TreeHaar.density]
  rfl

end Signed

end ChargeLimit.Thermal
