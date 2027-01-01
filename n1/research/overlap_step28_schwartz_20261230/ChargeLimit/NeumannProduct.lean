import ChargeLimit.NeumannClosure

/-! The optimized two-observable product bound, allowing degenerate energies. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

lemma covariance_scale (t r : ℝ) (V f g : Space I → ℝ) :
    covariance r V (fun x => t * f x) g = t * covariance r V f g := by
  rw [covariance,covariance,show (fun x => t*f x)*g = (fun x => t*(f*g) x) from
    funext fun x => mul_assoc _ _ _,mean_scale,mean_scale]
  ring

lemma Smooth.energy_scale (hf : Smooth r f) (hr : 0 < r)
    (V : Space I → ℝ) (m : I → ℝ) (t : ℝ) :
    mean r V (cost m (fun x => t*f x)) = t^2 * mean r V (cost m f) := by
  rw [← mean_scale]
  refine mean_congr hr _ fun x hx => ?_
  simp only [cost,partialAt,fderiv_const_mul ((hf _ hx).differentiableAt one_ne_zero),
    smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Lower.product (hs : Lower r κ m V) (hr : 0 < r)
    (hm : ∀ i, 0 < m i) (hk : 0 < κ) (hd : Potential r V)
    (hf : Smooth r f) (hg : Smooth r g) :
    (κ * covariance r V f g)^2 ≤ mean r V (cost m f) * mean r V (cost (fun i => (m i)⁻¹) g) := by
  have hq (t : ℝ) :
      0 ≤ mean r V (cost m f)*(t*t) + (-2*(κ * covariance r V f g))*t +
        mean r V (cost (fun i => (m i)⁻¹) g) := by
    have ht : Smooth r (fun x => t * f x) :=
      fun x hx => contDiffAt_const.mul (hf x hx)
    have he := hs.covariance_bound hr hm hk hd ht hg
    rw [covariance_scale,hf.energy_scale hr] at he
    linarith only [(mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans he]
  have hb := discrim_le_zero hq
  unfold discrim at hb
  nlinarith only [hb]

theorem Lower.poincare (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r)
    (hk : 0 < κ) (hd : Potential r V) (hf : Smooth r f) :
    κ * |covariance r V f f| ≤ mean r V (cost (fun _ => 1) f) := by
  have he := hs.covariance_bound hr (fun _ => zero_lt_one) hk hd hf hf
  simp only [inv_one] at he
  linarith only [he]

end ChargeLimit.Brascamp.Mesh
