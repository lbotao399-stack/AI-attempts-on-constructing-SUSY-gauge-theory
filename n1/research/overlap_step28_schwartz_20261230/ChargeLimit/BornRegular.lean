import ChargeLimit.BornDeriv

/-! Regularity off the diagonal for the use of integration by parts. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}
open scoped Matrix.Norms.L2Operator ContDiff
variable {μ : Fin 4}

lemma coord_smooth (i : Fin 4) : ContDiff ℝ 1 (fun x => coord x i) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff

lemma slash_smooth : ContDiff ℝ 1 slash := by
  unfold slash
  exact ContDiff.sum (fun i _ => (coord_smooth i).smul contDiff_const)

lemma radius_smooth : ContDiff ℝ 1 radius := by
  simp_rw [show radius = fun x => ∑ i, coord x i * coord x i from funext radius_eq]
  exact ContDiff.sum (fun i _ => (coord_smooth i).mul (coord_smooth i))

lemma rad_smooth (hx : x ≠ 0) (n : ℕ) : ContDiffAt ℝ 1 (rad n) x :=
  (radius_smooth.contDiffAt.pow n).inv (pow_ne_zero _ (radius_ne hx))

lemma first_smooth (hx : x ≠ 0) (M : Mat) (μ : Fin 4) :
    ContDiffAt ℝ 1 (first M μ) x := by
  have h := slash_smooth.contDiffAt (x:=x)
  have q := (h.mul (contDiffAt_const (c:=M))).mul h
  exact ((contDiffAt_const (c:=(2:ℂ))).smul (((coord_smooth μ).contDiffAt.mul (rad_smooth hx 5)).smul q)).sub
    ((rad_smooth hx 4).smul ((h.mul contDiffAt_const).mul contDiffAt_const))

lemma second_smooth (hx : x ≠ 0) (M : Mat) (μ : Fin 4) :
    ContDiffAt ℝ 1 (second M μ) x :=
  (rad_smooth hx 4).smul ((contDiffAt_const.mul slash_smooth.contDiffAt).mul contDiffAt_const)

end ChargeLimit.Born
