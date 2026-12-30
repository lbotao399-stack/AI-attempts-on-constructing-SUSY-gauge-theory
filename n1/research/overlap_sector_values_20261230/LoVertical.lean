import LoFlow
import LoImaginary

/-!
# Local covariance under imaginary displacements
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzGerm
variable {T : Theory} {W : ℂ → T.H} {v : T.H} {δ : ℝ}

theorem within {z w : ℂ} (p : ‖z‖ < δ/2) (q : ‖w‖ < δ/2) : ‖z+w‖ < δ :=
  (norm_add_le z w).trans_lt (by linarith)

theorem vertical (p : 0 < δ) (d : DifferentiableOn ℂ W (Metric.ball 0 δ))
    (u : ∀ t : ℝ, |t| < δ → W (it t) = T.U.lor (boost t) v)
    (y : ℝ) (hy : |y| < δ/2) {z : ℂ} (hz : ‖z‖ < δ/2) :
    W (it y + z) = T.U.lor (boost y) (W z) := by
  let f := fun w : ℂ => W (it y + w)
  let g := fun w : ℂ => T.U.lor (boost y) (W w)
  have fit : MapsTo (fun w : ℂ => it y + w) (Metric.ball 0 (δ/2)) (Metric.ball 0 δ) := by
    intro w hw
    rw [Metric.mem_ball,dist_zero_right] at hw ⊢
    exact within (by rwa [it_norm]) hw
  have hf : DifferentiableOn ℂ f (Metric.ball 0 (δ/2)) :=
    d.comp ((differentiableOn_const (it y)).add differentiableOn_id) fit
  have hg : DifferentiableOn ℂ g (Metric.ball 0 (δ/2)) := by
    have cut := d.mono (Metric.ball_subset_ball (show δ/2 ≤ δ by linarith))
    exact (T.U.lor (boost y)).toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn cut
  have e (t : ℝ) (k : |t| < δ/2) : f (it t) = g (it t) := by
    have b : |y+t| < δ := (abs_add_le y t).trans_lt (by linarith)
    unfold f g
    rw [← it_add,u _ b,u t (by linarith),boost_add,map_mul]
    rfl
  exact uniqueness (half_pos p) hf hg e (show z ∈ Metric.ball 0 (δ/2) by
    rwa [Metric.mem_ball,dist_zero_right])

theorem modulus (p : 0 < δ) (d : DifferentiableOn ℂ W (Metric.ball 0 δ))
    (u : ∀ t : ℝ, |t| < δ → W (it t) = T.U.lor (boost t) v)
    {z : ℂ} (hz : ‖z‖ < δ/2) : ‖W z‖ = ‖W (z.re : ℂ)‖ := by
  have a : |(-z.im)| < δ/2 := by rw [abs_neg]; exact (Complex.abs_im_le_norm z).trans_lt hz
  have b : ‖(z.re:ℂ)‖ < δ/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm z).trans_lt hz
  have e := vertical p d u _ a b
  have q : it (-z.im) + (z.re:ℂ) = z := by
    rw [it,Complex.ofReal_neg,neg_neg,add_comm,Complex.re_add_im]
  rw [q] at e
  rw [e,LinearIsometryEquiv.norm_map]

#print axioms LorentzGerm.within
#print axioms LorentzGerm.vertical
#print axioms LorentzGerm.modulus
end LorentzGerm
