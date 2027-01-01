import ChargeLimit.GMSlope

/-! A uniform third-order remainder in the external momentum after the mass and radial rescaling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}

lemma Control.taylor (hc : Control i j δ C) (hp : (r,h,u) ∈ strip)
    (ht : 0 ≤ t) (hs : t ≤ δ) :
    |Screening.even (total i j r h u) t - coefficient i j r h u * t^2| ≤ C*t*t^2 := by
  let F := model i j
  let p : Data := ((r,h,u),0)
  have hx (s : ℝ) (hy : |s| ≤ t) : slide p s ∈ tube δ := ⟨hp,abs_le.mp (hy.trans hs)⟩
  have hv (s : ℝ) (hy : |s| ≤ t) : ContDiffAt ℝ 3 F (slide p s) := hc.smooth _ (hx s hy)
  apply Infrared.even_error (f':=fun s => dir F (slide p s))
    (f'':=fun s => dir (dir F) (slide p s)) ht (mul_nonneg hc.pos ht)
  · intro s hy
    exact ((hv s hy).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (slide_deriv p s)
  · intro s hy
    exact ((dir_three (hv s hy)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      s (slide_deriv p s)
  intro s hy
  rw [coefficient_dir i j (strip_safe hp),← mul_assoc,show (2:ℝ) * (1/2) = 1 by norm_num,one_mul]
  refine (hc.lip _ (hx s hy) _ (hc.origin hp)).trans (mul_le_mul_of_nonneg_left ?_ hc.pos)
  simp only [slide,p,Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,norm_zero,Real.norm_eq_abs]
  exact max_le ht hy

end ChargeLimit.VectorLoop.MeshLimit
