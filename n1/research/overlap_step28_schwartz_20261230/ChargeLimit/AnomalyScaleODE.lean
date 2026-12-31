import ChargeLimit.AnomalyCovariant
import ChargeLimit.AnomalyRescale

/-! The infinitesimal Euler equation on a fixed pair really is a
second-order ordinary differential equation along dilations. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered
variable (W : IsWightman R)

def evaluate (C : Form) (f g : Test) (t : ℝ) := C (rescale t f) (rescale t g)

lemma evaluate_zero (C : Form) (f g : Test) : evaluate C f g 0 = C f g := by
  rw [evaluate,scale_flow.zero,scale_flow.zero]

lemma evaluate_e (C : Form) (f g : Test) (t : ℝ) :
    evaluate (E C) f g t = evaluate C (radial f) g t + evaluate C f (radial g) t := by
  simp only [evaluate,E,total_apply,radial_rescale]

lemma first (f g : Test) (t : ℝ) :
    HasDerivAt (evaluate (corr W) f g) (evaluate (E (corr W)) f g t) t := by
  rw [evaluate_e]
  exact along scale_flow W t f g

lemma second_derivative (f g : Test) (t : ℝ) :
    HasDerivAt (evaluate (E (corr W)) f g) (evaluate (E (E (corr W))) f g t) t := by
  rw [evaluate_e]
  rw [show evaluate (E (corr W)) f g =
    (fun u => evaluate (corr W) (radial f) g u + evaluate (corr W) f (radial g) u)
    from funext (evaluate_e _ _ _)]
  exact (first W (radial f) g t).add (first W f (radial g) t)

lemma second_conserved (A : Supersymmetry R) (h : conserved R 0 1) (f g : Test) (t : ℝ) :
    HasDerivAt (evaluate (E (corr W)) f g)
      (-14 * evaluate (E (corr W)) f g t - 48 * evaluate (corr W) f g t) t := by
  have hc := congrArg (fun B => evaluate B f g t) (conserved_scale W A h)
  have he := second_derivative W f g t
  simp only [evaluate,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,
    ← Complex.coe_smul,smul_eq_mul] at hc
  push_cast at hc
  have hh : evaluate (E (E (corr W))) f g t =
      -14 * evaluate (E (corr W)) f g t - 48 * evaluate (corr W) f g t := by
    unfold evaluate
    linear_combination hc
  rwa [hh] at he

end ChargeLimit.Anomaly
