import ChargeLimit.NeumannRate

/-! The nonsymmetric grid curvature tends to the ambient Hessian with the correct sign. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def hess (V : Space I → ℝ) (x : Space I) := fderiv ℝ (fderiv ℝ V) x

theorem bend_to (i j : I) (hv : ContDiffAt ℝ 2 V x) :
    Tendsto (fun p : ℝ × Space I => bend V i j p.1 p.2)
      (approach x) (𝓝 (hess V x (axis i) (axis j))) := by
  have hs := (hv.of_le (m:=1) (by norm_num)).eventually (by simp)
  have ha := segment (x:=x) (P:=fun _ z => ContDiffAt ℝ 1 V z) i
    ((site x).eventually hs)
  have hb := segment (x:=x) (P:=fun h z => ContDiffAt ℝ 1 V (move z h j)) i
    ((move_to j x).eventually hs)
  let G := fun h z => rate V j h z * delta (partialAt V i) j h z
  have hg : Tendsto (fun p : ℝ × Space I => G p.1 p.2)
      (approach x) (𝓝 (hess V x (axis i) (axis j))) := by
    have hd : ContDiffAt ℝ 1 (partialAt V i) x :=
      (hv.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
    simpa only [G,hess,entry i j hv,one_mul] using
      (rate_to j hv.continuousAt).mul (forward j hd)
  have ht := scaled (F:=rate V j) (G:=G) (b:=fun h => -h) i
    (fun _ hh => neg_ne_zero.mpr hh.ne') (by
      filter_upwards [positive x,ha,hb] with p hp hu hw
      intro s hs
      exact rate_deriv i j s hp ((hu s hs).differentiableAt one_ne_zero)
        ((hw s hs).differentiableAt one_ne_zero)) hg
  exact ht.congr' (Eventually.of_forall fun p => by
    simp only [bend,mul_neg,div_neg,← neg_div,neg_sub,sq])

end ChargeLimit.Brascamp.Mesh
