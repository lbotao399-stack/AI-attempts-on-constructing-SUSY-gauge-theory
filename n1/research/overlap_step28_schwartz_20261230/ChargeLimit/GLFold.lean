import ChargeLimit.GLMixed

/-! Linearity for mixed derivatives of the actual complexified wave, without a formal differentiation convention. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)
variable {α δ x y X Y J K : ℂ}

def Cross (f : ℂ → ℂ → ℂ) (d : ℂ) : Prop :=
  (∀ b, DifferentiableAt ℂ (fun a => f a b) 0) ∧
    HasDerivAt (fun b => deriv (fun a => f a b) 0) d 0

lemma Cross.scale {f : ℂ → ℂ → ℂ} {d : ℂ} (hf : Cross f d) (c : ℂ) :
    Cross (fun a b => c * f a b) (c*d) := by
  refine ⟨fun b => (hf.1 b).const_mul c,?_⟩
  have he (b : ℂ) : deriv (fun a => c * f a b) 0 = c * deriv (fun a => f a b) 0 :=
    (((hf.1 b).hasDerivAt).const_mul c).deriv
  simp_rw [he]
  exact hf.2.const_mul c

lemma Cross.sum {f : Fin 4 → ℂ → ℂ → ℂ} {d : Vec} (hf : ∀ j, Cross (f j) (d j)) :
    Cross (fun a b => ∑ j, f j a b) (∑ j, d j) := by
  have he (b : ℂ) := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => ((hf j).1 b).hasDerivAt
  refine ⟨fun b => (he b).differentiableAt,?_⟩
  simp_rw [fun b => (he b).deriv]
  exact HasDerivAt.fun_sum fun j _ => (hf j).2

lemma multiplier_cross (l : ℝ) (i : Fin 4) (r : ℝ) (w : Space) (m n p q : Fin 4) :
    Cross (multiplier l i r w m n p q) (legMixed l i r w m n p q) := by
  refine ⟨fun b => ?_, multiplier_both l i r w m n p q⟩
  unfold multiplier wave
  exact (factor_diff _ _ _ _ _ _).differentiableAt

end ChargeLimit.VectorLoop
