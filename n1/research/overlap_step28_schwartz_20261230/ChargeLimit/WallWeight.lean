import ChargeLimit.BoxSpace

/-! Control of conjugation on each face by a slowly varying diagonal weight. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}

structure Slow (δ : ℝ) (W : Chart.Field N) : Prop where
  pos : ∀ i, 0 < W i
  close : ∀ {x y}, Chart.Near 1 x y → |W x / W y - 1| ≤ δ

lemma Slow.inv (h : Slow δ W) : Slow δ W⁻¹ := by
  refine ⟨fun i => inv_pos.mpr (h.pos _),fun {x y} he => ?_⟩
  simp only [Pi.inv_apply,inv_div_inv]
  apply h.close
  exact (LocalResponse.near y x).mono
    ((LocalResponse.comm y x).le.trans (LocalResponse.steps_le he))

def anchor (f : Face N) : Index N := (slot f 0,0)

lemma here_diff (h : Slow δ W) (hd : 0 ≤ δ) (f : Face N) (Y : Chart.Field N) :
    ‖(W (anchor f))⁻¹ • here f (W * Y) - here f Y‖ ≤ δ * ‖here f Y‖ := by
  have he := mul_nonneg hd (norm_nonneg (here f Y))
  change ‖((W (anchor f))⁻¹ • (0:ℝ) - 0,
    (W (anchor f))⁻¹ • read f (W * Y) - read f Y)‖ ≤ _
  rw [Prod.norm_def,smul_zero,sub_zero,norm_zero]
  refine max_le he ((pi_norm_le_iff_of_nonneg he).mpr fun i =>
    (pi_norm_le_iff_of_nonneg he).mpr fun a => ?_)
  let j : Index N := (slot f i,a)
  have hx : Chart.Near 1 j (anchor f) := Chart.together (Chart.hit f i) (Chart.hit f 0)
  change ‖(W (anchor f))⁻¹ * (W j * Y j) - Y j‖ ≤ _
  rw [Real.norm_eq_abs,show (W (anchor f))⁻¹ * (W j * Y j) - Y j =
    (W j / W (anchor f) - 1) * Y j by ring,abs_mul]
  refine mul_le_mul (h.close hx) ?_ (abs_nonneg _) hd
  rw [Chart.here_norm,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (read f Y i) a).trans (norm_le_pi_norm _ i)

end ChargeLimit.BoxLaw
