import Polar

/-! Unscaled identities for the regularized spin block. The factor four
in its circle law comes from the unit-strength projector shift and the half-overlap
normalization. The skew identity uses the Wilson polar factor exactly. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem small_column (U : Bkg N) (X : Plane N) (reg : (shifted X U).det ≠ 0) :
    pauliD U * ((shifted X U)⁻¹ * X) = X * small X U := by
  have eq : shifted X U * ((shifted X U)⁻¹ * X) = X := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr reg),
      Matrix.one_mul]
  rw [shifted,Matrix.add_mul,Matrix.mul_assoc] at eq
  rw [small,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc Xᴴ]
  exact eq_sub_of_add_eq eq

theorem small_gw (U : Bkg N) (X : Plane N) (safe : Safe (rotated axes U).H)
    (reg : (shifted X U).det ≠ 0) (unit : Xᴴ * X = 1) :
    small X U + (small X U)ᴴ = (4:ℂ) • ((small X U)ᴴ * small X U) := by
  let W := rotated axes U
  let v := (shifted X U)⁻¹ * X
  let S := small X U
  have dv : W.overlap * v = X * S := small_column U X reg
  have xv : Xᴴ * v = 1 - S := by
    unfold S v small
    rw [sub_sub_cancel, Matrix.mul_assoc]
  have vx : vᴴ * X = 1 - Sᴴ := by
    have h := congrArg Matrix.conjTranspose xv
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sub,Matrix.conjTranspose_one] at h
  have left : vᴴ * W.overlap * v = S - Sᴴ*S := by
    rw [Matrix.mul_assoc,dv,← Matrix.mul_assoc,vx,Matrix.sub_mul,Matrix.one_mul]
  have right : vᴴ * star W.overlap * v = Sᴴ - Sᴴ*S := by
    rw [Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_mul,dv,
      Matrix.conjTranspose_mul,Matrix.mul_assoc,xv,Matrix.mul_sub,Matrix.mul_one]
  have gram : vᴴ * (star W.overlap * W.overlap) * v = Sᴴ*S := by
    rw [← Matrix.mul_assoc vᴴ (star W.overlap) W.overlap,Matrix.mul_assoc (vᴴ * star W.overlap),
      Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_mul,dv,
      Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,unit,Matrix.one_mul]
  have gw := gw_circle W safe
  rw [← frame_normal W safe] at gw
  have eq := congrArg (fun M : Op (Model N) => vᴴ * M * v) gw
  rw [Matrix.mul_add,Matrix.add_mul,left,right,Matrix.mul_add,Matrix.add_mul,gram] at eq
  calc
    S + Sᴴ = S - Sᴴ*S + (Sᴴ - Sᴴ*S) + (Sᴴ*S + Sᴴ*S) := by abel
    _ = (4:ℂ) • (Sᴴ*S) := by rw [eq]; module

theorem polar_skew (U : Bkg N) (safe : Safe (rotated axes U).H) :
    let W := rotated axes U
    W.H0 - star W.H0 = (2:ℂ) • (star W.overlap * W.H0 - star W.H0 * W.overlap) := by
  let W := rotated axes U
  have hp : star W.overlap * W.H0 = (1/2 : ℝ) • (W.H0 + polarR W) := by
    have h := congrArg star (polar_overlap W safe)
    rwa [star_mul,star_star,star_smul,star_trivial (1/2 : ℝ),star_add,star_star,polarR_star W safe] at h
  change W.H0 - star W.H0 = (2:ℂ) • (star W.overlap * W.H0 - star W.H0 * W.overlap)
  rw [hp,polar_overlap W safe]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]
  ring

theorem small_skew (U : Bkg N) (X : Plane N) (safe : Safe (rotated axes U).H)
    (reg : (shifted X U).det ≠ 0) :
    let A := (rotated axes U).H0
    let v := (shifted X U)⁻¹ * X
    let C := Xᴴ * A * v
    vᴴ * (A - star A) * v = (2:ℂ) • ((small X U)ᴴ * C - Cᴴ * small X U) := by
  let W := rotated axes U
  let v := (shifted X U)⁻¹ * X
  have dv : W.overlap * v = X * small X U := small_column U X reg
  have left : vᴴ * (star W.overlap * W.H0) * v =
      (small X U)ᴴ * (Xᴴ * W.H0 * v) := by
    rw [← Matrix.mul_assoc vᴴ (star W.overlap) W.H0,Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_mul,
      dv,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have right : vᴴ * (star W.H0 * W.overlap) * v =
      (Xᴴ * W.H0 * v)ᴴ * small X U := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ W.overlap,dv,Matrix.conjTranspose_mul (Xᴴ * W.H0) v,
      Matrix.conjTranspose_mul Xᴴ W.H0,Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  dsimp only
  rw [polar_skew U safe,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    left,right]

#print axioms small_column
#print axioms small_gw
#print axioms polar_skew
#print axioms small_skew
end Actual1655.EvenFlux
