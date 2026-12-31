import ChargeLimit.BornRegular

/-! Real derivatives of the complex-valued Euclidean massless
potential. All identities are between genuine functions off zero. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube
variable {x : Space} {μ i k : Fin 4}

def partialAt (i : Fin 4) (f : Space → ℂ) (x : Space) :=
  fderiv ℝ f x (unit i)

lemma scalar_path {f : Space → ℂ} {d : ℂ} (hs : ContDiffAt ℝ 1 f x)
    (hd : HasDerivAt (fun t => f (walk x μ t)) d 0) :
    partialAt μ f x = d := by
  have he : DifferentiableAt ℝ f (walk x μ 0) := by
    rw [walk_zero]
    exact hs.differentiableAt (by simp)
  simpa only [partialAt,walk_zero] using
    (he.hasFDerivAt.comp_hasDerivAt 0 (walk_deriv x μ)).unique hd

lemma potential_deriv (hx : x ≠ 0) (k : Fin 4) :
    partialAt k (rad 1) x = -2 * coord x k * rad 2 x := by
  simpa only [Nat.cast_zero,zero_add,mul_one] using
    scalar_path (rad_smooth hx 1) (rad_walk hx k 0)

lemma coord_deriv (hx : x ≠ 0) (i k : Fin 4) :
    partialAt i (fun y => coord y k * rad 2 y) x = H x i k := by
  have h := scalar_path ((coord_smooth k).contDiffAt.mul (rad_smooth hx 2))
    ((coord_walk x i k).mul (rad_walk hx i 1))
  have e : delta k i = delta i k := by simp [delta,eq_comm]
  rw [h,walk_zero,e]
  norm_num [H,rad]
  field_simp [radius_ne hx]
  ring

theorem from_potential (hx : x ≠ 0) (i k : Fin 4) :
    H x i k = -(1 / 2:ℂ) * partialAt i (partialAt k (rad 1)) x := by
  have he : partialAt k (rad 1) =ᶠ[𝓝 x] fun y => (-2:ℂ) • (coord y k * rad 2 y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [potential_deriv hy,smul_eq_mul,mul_assoc]
  have hc := ((coord_smooth k).contDiffAt.mul (rad_smooth hx 2)).differentiableAt (by simp)
  unfold partialAt at *
  rw [he.fderiv_eq (𝕜:=ℝ),show (fun y => (-2:ℂ) • (coord y k * rad 2 y)) =
    (-2:ℂ) • (fun y => coord y k * rad 2 y) from rfl,fderiv_const_smul hc,
      _root_.smul_apply,smul_eq_mul]
  change _ = _ * (_ * partialAt _ _ _)
  rw [coord_deriv hx]
  ring

end ChargeLimit.Born
