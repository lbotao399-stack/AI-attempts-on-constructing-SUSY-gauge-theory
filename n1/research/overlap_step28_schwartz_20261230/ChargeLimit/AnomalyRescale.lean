import ChargeLimit.AnomalyFlow
import ChargeLimit.AnomalyRadial
import ChargeLimit.ScaleTest

/-! The actual scale family occurring in the interaction test,
parametrized by minus the logarithm of the scale. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}

def rescale (t : ℝ) (f : Test) := dilate (Real.exp (-t)) f

lemma rescale_eq (t : ℝ) (f : Test) (u : X) :
    rescale t f u = f (Real.exp t • u) := by
  rw [rescale,dilate_apply (Real.exp_pos _),Real.exp_neg,inv_inv]

lemma radial_eq (f : Test) (u : X) : radial f u = fderiv ℝ f u u := by
  have he : (∑ i, u i • e i) = u := by
    ext i
    simp [e,Pi.single_apply]
  calc
    _ = ∑ i, u i • fderiv ℝ f u (e i) := by
      simp only [radial,LinearMap.sum_apply,sum_apply,field_eq]
    _ = fderiv ℝ f u (∑ i, u i • e i) := by rw [map_sum]; simp only [map_smul]
    _ = _ := by rw [he]

lemma scale_flow : Flow rescale radial where
  zero f := by ext u; simp [rescale_eq]
  cont f := by
    let B : ℝ → Transform := fun t => Real.exp t • ContinuousLinearMap.id ℝ X
    have h : Continuous B := by unfold B; fun_prop
    apply affine_continuous (fun _ => 0) B (fun t => B (-t)) continuous_const h
      (h.comp continuous_neg) _ f
    · intro t u
      simp [rescale_eq,B]
    · intro t u
      simp [B,smul_smul,← Real.exp_add]
  point f t u := by
    simp only [rescale_eq,radial_eq]
    exact ((f.smooth 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_exp t).smul_const u)

lemma rescale_add (s t : ℝ) (f : Test) :
    rescale s (rescale t f) = rescale (s+t) f := by
  ext u
  simp only [rescale_eq,Real.exp_add,smul_smul,mul_comm (Real.exp t)]

lemma radial_rescale (t : ℝ) (f : Test) :
    radial (rescale t f) = rescale t (radial f) := by
  ext u
  have h := scale_flow.point (rescale t f) 0 u
  simp only [scale_flow.zero,rescale_add] at h
  have h' := (scale_flow.point f (0+t) u).scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const t)
  simp only [zero_add,Function.comp_def,one_smul] at h'
  exact h.unique h'

end ChargeLimit.Anomaly
