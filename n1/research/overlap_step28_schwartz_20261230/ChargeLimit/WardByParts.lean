import ChargeLimit.WardPhase
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integration by parts is on the compact test alone. The
exponential waves may grow in one direction of Euclidean time. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (partial_eq partial_compact)
open Tubes FourierTransform LineDeriv
open scoped Real FourierTransform ComplexConjugate
variable {s : ℝ} {f : Test}

lemma parts (hf : HasCompactSupport (⇑f)) (s : ℝ) (p : X) (μ : Fin 4) :
    (∫ x, partialTest f μ x * plane s p x) =
      -(clock μ * multiplier μ p) * ∫ x, f x * plane s p x := by
  let G := plane s p
  have hG := plane_smooth s p
  have ha : Integrable (fun x => partialTest f μ x * G x) :=
    ((partialTest f μ).continuous.mul hG.continuous).integrable_of_hasCompactSupport
      ((partial_compact hf μ).mul_right)
  have hb : Integrable (fun x => f x * G x) :=
    (f.continuous.mul hG.continuous).integrable_of_hasCompactSupport hf.mul_right
  have hc : Integrable (fun x => f x * fderiv ℝ G x (axisVector μ)) := by
    simp_rw [show ∀ x, fderiv ℝ G x (axisVector μ) =
      clock μ * multiplier μ p * G x from fun x => plane_deriv s p x μ,
      mul_left_comm (f _) (clock μ * multiplier μ p)]
    exact hb.const_mul _
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (f:=⇑f) (g:=G) (v:=axisVector μ) ha hc hb
    (fun _ _ => f.differentiableAt) (fun _ _ => hG.differentiable (by simp) _)
  change (∫ x, f x * fderiv ℝ (plane s p) x (axisVector μ)) =
    -(∫ x, partialTest f μ x * plane s p x) at he
  simp_rw [plane_deriv,mul_left_comm (f _) (clock μ * multiplier μ p),integral_const_mul] at he
  rw [neg_mul,he,neg_neg]

theorem differentiated_wave (hs : 0 < s) (hf : HasCompactSupport (⇑f)) (p : X) (μ : Fin 4) :
    integralWave hs (partial_compact hf μ) p =
      -(clock μ * multiplier μ p) * integralWave hs hf p :=
  parts hf s p μ

end ChargeLimit.LatticeWard
