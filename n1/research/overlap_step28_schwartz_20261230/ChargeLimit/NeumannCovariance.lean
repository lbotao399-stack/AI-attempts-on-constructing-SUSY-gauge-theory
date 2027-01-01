import ChargeLimit.NeumannMoment

/-! Spatially weighted covariance for the actual Gibbs integral with reflecting walls. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def mean (r : ℝ) (V f : Space I → ℝ) := moment r V f / total r V
def covariance (r : ℝ) (V f g : Space I → ℝ) :=
  mean r V (f*g) - mean r V f * mean r V g

lemma domain_pos (I : Type) [Fintype I] (hr : 0 < r) : 0 < volume (domain I r) := by
  rw [domain,volume_pi_pi]
  simp only [Real.volume_Ico,sub_neg_eq_add,Finset.prod_const]
  positivity

lemma Potential.positive (hd : Potential r V) (hr : 0 < r) : 0 < total r V := by
  have hi := (fixed hd.cont).integrable hr
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi).mpr
  exact (domain_pos I hr).trans_le (measure_mono fun _ hx => ⟨(Real.exp_pos _).ne',hx⟩)

lemma normalize {a b c d e z : ℝ} (hz : 0 < z)
    (hh : 2*κ * |z*a-b*c| ≤ z*(d+e)) :
    2*κ * |a/z-(b/z)*(c/z)| ≤ d/z + e/z := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
  rw [mul_left_comm,← abs_of_pos (sq_pos_of_pos hz),← abs_mul]
  rw [abs_of_pos (sq_pos_of_pos hz)]
  exact le_trans (le_of_eq (congrArg (fun x => 2*κ*|x|) (by field_simp))) (hh.trans_eq (by field_simp))

theorem Strong.covariance_bound (hs : Strong r κ m V) (hr : 0 < r)
    (hm : ∀ i, 0 < m i) (hk : 0 ≤ κ) (hd : Potential r V)
    (hf : Smooth r f) (hg : Smooth r g) :
    2*κ * |covariance r V f g| ≤
      mean r V (cost m f) + mean r V (cost (fun i => (m i)⁻¹) g) :=
  normalize (hd.positive hr) (hs.unnormalized hr hm hk hd hf hg)

end ChargeLimit.Brascamp.Mesh
