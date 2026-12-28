import LocalBounds.DottedPaths
/-! Infinitesimal right-handed actions on the original point fields.
A finite tensor presentation of each orbit is sufficient. The derivative
witness is unique along the three actual one-parameter curves. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

variable (poly : tensorOrbits A)

def Compose.orbitSlope (poly : tensorOrbits A) (x : V) : Mat2 →ₗ[ℂ] V :=
  (orbit_jet poly x).choose

theorem Compose.orbit_change (h : dottedTangent P X) (x : V) :
    dottedChange (fun u => A (P u) x) (orbitSlope poly x X) :=
  (orbit_jet poly x).choose_spec P X h

def Compose.dottedGenerator (poly : tensorOrbits A) (h : dottedTangent P X) :
    Module.End ℂ V where
  toFun x := orbitSlope poly x X
  map_add' x y := by
    have eq := orbit_change poly h (x+y)
    simp only [map_add] at eq
    exact change_unique eq (change_add (orbit_change poly h x) (orbit_change poly h y))
  map_smul' c x := by
    have eq := orbit_change poly h (c • x)
    simp only [map_smul] at eq
    exact change_unique eq (change_smul (orbit_change poly h x) c)

def Compose.rightH (poly : tensorOrbits A) := dottedGenerator poly curve_h_tangent
def Compose.rightE (poly : tensorOrbits A) := dottedGenerator poly curve_e_tangent
def Compose.rightF (poly : tensorOrbits A) := dottedGenerator poly curve_f_tangent

theorem Compose.generator_conjugate (h : dottedTangent P X) (r : SL2) (x : V) :
    A r (dottedGenerator poly h x) = orbitSlope poly (A r x) (dottedAd r X) := by
  have k := orbit_change poly (conjugate_tangent h r) (A r x)
  have eq (u : ℂ) : A (r * P u * r⁻¹) (A r x) = A r (A (P u) x) := by
    rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,LinearEquiv.mul_apply]
  simp_rw [eq] at k
  exact change_unique (change_map (orbit_change poly h x) (A r).toLinearMap) k

theorem Compose.generator_triple (x : V) (a b c : ℂ) :
    orbitSlope poly x (a • tangentH + b • tangentE + c • tangentF) =
      a • rightH poly x + b • rightE poly x + c • rightF poly x := by
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  rfl

theorem Compose.dotted_determinant (r : SL2) :
    dottedMatrix r 0 0 * dottedMatrix r 1 1 - dottedMatrix r 0 1 * dottedMatrix r 1 0 = 1 := by
  unfold dottedMatrix
  rw [← map_mul,← map_mul,← map_sub,← Matrix.det_fin_two,r.property,map_one]

theorem Compose.ad_h (r : SL2) :
    let a := dottedMatrix r 0 0
    let b := dottedMatrix r 0 1
    let c := dottedMatrix r 1 0
    let d := dottedMatrix r 1 1
    dottedAd r tangentH = (a*d+b*c) • tangentH + (-2*a*b) • tangentE + (2*c*d) • tangentF := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [dottedAd,dottedMatrix,tangentH,tangentE,tangentF,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem Compose.ad_e (r : SL2) :
    let a := dottedMatrix r 0 0
    let c := dottedMatrix r 1 0
    dottedAd r tangentE = (-a*c) • tangentH + (a^2) • tangentE + (-(c^2)) • tangentF := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [dottedAd,dottedMatrix,tangentH,tangentE,tangentF,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem Compose.ad_f (r : SL2) :
    let b := dottedMatrix r 0 1
    let d := dottedMatrix r 1 1
    dottedAd r tangentF = (b*d) • tangentH + (-(b^2)) • tangentE + (d^2) • tangentF := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [dottedAd,dottedMatrix,tangentH,tangentE,tangentF,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem Compose.rotate_h (r : SL2) (x : V) :
    let a := dottedMatrix r 0 0
    let b := dottedMatrix r 0 1
    let c := dottedMatrix r 1 0
    let d := dottedMatrix r 1 1
    A r (rightH poly x) = (a*d+b*c) • rightH poly (A r x) +
      (-2*a*b) • rightE poly (A r x) + (2*c*d) • rightF poly (A r x) := by
  rw [rightH,generator_conjugate,ad_h,generator_triple]
  rfl

theorem Compose.rotate_e (r : SL2) (x : V) :
    let a := dottedMatrix r 0 0
    let c := dottedMatrix r 1 0
    A r (rightE poly x) = (-a*c) • rightH poly (A r x) +
      (a^2) • rightE poly (A r x) + (-(c^2)) • rightF poly (A r x) := by
  rw [rightE,generator_conjugate,ad_e,generator_triple]
  rfl

theorem Compose.rotate_f (r : SL2) (x : V) :
    let b := dottedMatrix r 0 1
    let d := dottedMatrix r 1 1
    A r (rightF poly x) = (b*d) • rightH poly (A r x) +
      (-(b^2)) • rightE poly (A r x) + (d^2) • rightF poly (A r x) := by
  rw [rightF,generator_conjugate,ad_f,generator_triple]
  rfl

#print axioms XuGap.Compose.orbit_change
#print axioms XuGap.Compose.generator_conjugate
#print axioms XuGap.Compose.generator_triple
#print axioms XuGap.Compose.dotted_determinant
#print axioms XuGap.Compose.ad_h
#print axioms XuGap.Compose.ad_e
#print axioms XuGap.Compose.ad_f
#print axioms XuGap.Compose.rotate_h
#print axioms XuGap.Compose.rotate_e
#print axioms XuGap.Compose.rotate_f
end XuGap
