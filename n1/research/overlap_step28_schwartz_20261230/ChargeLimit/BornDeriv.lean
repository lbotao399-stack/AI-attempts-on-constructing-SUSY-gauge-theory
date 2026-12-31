import ChargeLimit.BornColumns

/-! First derivatives at real nonzero separation in each coordinate.
These formulas retain the full spin matrix, including both chiralities. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}
open scoped Matrix.Norms.L2Operator ContDiff
variable {μ : Fin 4}

def dQ (M : Mat) (μ : Fin 4) (x : Space) :=
  gamma μ * M * slash x + slash x * M * gamma μ

def dAxial (M : Mat) (μ : Fin 4) (x : Space) :=
  (coord x μ * rad 5 x) • dQ M μ x +
    (rad 5 x + coord x μ * (-10 * coord x μ * rad 6 x)) • Q M x

def dRight (M : Mat) (μ : Fin 4) (x : Space) :=
  rad 4 x • (gamma μ * M * gamma μ) +
    (-8 * coord x μ * rad 5 x) • (slash x * M * gamma μ)

def dFirst (M : Mat) (μ : Fin 4) (x : Space) :=
  (2:ℂ) • dAxial M μ x - dRight M μ x

def dSecond (M : Mat) (μ : Fin 4) (x : Space) :=
  rad 4 x • (gamma μ * gamma μ * M) +
    (-8 * coord x μ * rad 5 x) • (gamma μ * slash x * M)

lemma walk4 (hx : x ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun t => rad 4 (walk x μ t)) (-8 * coord x μ * rad 5 x) 0 := by
  have h := rad_walk hx μ 3
  norm_num at h
  simpa only [neg_mul] using h

lemma walk5 (hx : x ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun t => rad 5 (walk x μ t)) (-10 * coord x μ * rad 6 x) 0 := by
  have h := rad_walk hx μ 4
  norm_num at h
  simpa only [neg_mul] using h

lemma Q_walk (x : Space) (μ : Fin 4) (M : Mat) :
    HasDerivAt (fun t => Q M (walk x μ t)) (dQ M μ x) 0 := by
  simpa only [Q,dQ,walk_zero] using!
    (((slash_walk x μ).mul_const M).mul (slash_walk x μ))

lemma axial_walk (hx : x ≠ 0) (μ : Fin 4) (M : Mat) :
    HasDerivAt (fun t => axial M μ (walk x μ t)) (dAxial M μ x) 0 := by
  have h := ((coord_walk x μ μ).mul (walk5 hx μ)).smul (Q_walk x μ M)
  simpa only [axial,dAxial,Pi.mul_apply,walk_zero,delta,if_true,one_mul] using! h

lemma right_walk (hx : x ≠ 0) (μ : Fin 4) (M : Mat) :
    HasDerivAt (fun t => rightLine M μ (walk x μ t)) (dRight M μ x) 0 := by
  simpa only [rightLine,dRight,walk_zero] using!
    ((walk4 hx μ).smul (((slash_walk x μ).mul_const M).mul_const (gamma μ)))

lemma first_walk (hx : x ≠ 0) (μ : Fin 4) (M : Mat) :
    HasDerivAt (fun t => first M μ (walk x μ t)) (dFirst M μ x) 0 :=
  ((axial_walk hx μ M).const_smul (2:ℂ)).sub (right_walk hx μ M)

lemma second_walk (hx : x ≠ 0) (μ : Fin 4) (M : Mat) :
    HasDerivAt (fun t => second M μ (walk x μ t)) (dSecond M μ x) 0 := by
  simpa only [second,dSecond,walk_zero] using!
    ((walk4 hx μ).smul (((slash_walk x μ).const_mul (gamma μ)).mul_const M))

end ChargeLimit.Born
