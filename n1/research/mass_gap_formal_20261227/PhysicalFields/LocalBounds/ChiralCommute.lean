import LocalBounds.FlipOrbit
/-! The left infinitesimal action commutes with all three right
generators. The conjugated adjoint coefficients along an ordinary
matrix curve have zero dotted derivative. -/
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

variable (poly : tensorOrbits A) (h : dottedTangent P X)

theorem Compose.commute_left_h (x : V) :
    dottedGenerator poly h (rightH (flip_orbit poly) x) =
      rightH (flip_orbit poly) (dottedGenerator poly h x) := by
  have law (u : ℂ) := rotate_h (flip_orbit poly) (flipSpin (P u)) x
  simp only [flip_entry,flip_action,sq] at law
  have k := generator_change poly h (rightH (flip_orbit poly) x)
  simp [law] at k
  have path := generator_change poly h x
  have a := h.2 0 0
  have b := h.2 0 1
  have c := h.2 1 0
  have d := h.2 1 1
  have jet := change_add (change_add
    (change_product (jet_add (jet_mul a d) (jet_mul b c))
      (change_map path (rightH (flip_orbit poly))))
    (change_product (jet_mul (jet_const_mul (-2) a) b)
      (change_map path (rightE (flip_orbit poly)))))
    (change_product (jet_mul (jet_const_mul 2 c) d)
      (change_map path (rightF (flip_orbit poly))))
  simp [h.1,Matrix.one_apply] at jet
  exact change_unique k jet

theorem Compose.commute_left_e (x : V) :
    dottedGenerator poly h (rightE (flip_orbit poly) x) =
      rightE (flip_orbit poly) (dottedGenerator poly h x) := by
  have law (u : ℂ) := rotate_e (flip_orbit poly) (flipSpin (P u)) x
  simp only [flip_entry,flip_action,sq] at law
  have k := generator_change poly h (rightE (flip_orbit poly) x)
  simp [law] at k
  have path := generator_change poly h x
  have a := h.2 0 0
  have c := h.2 1 0
  have jet := change_add (change_add
    (change_product (jet_mul (jet_const_mul (-1) a) c)
      (change_map path (rightH (flip_orbit poly))))
    (change_product (jet_mul a a)
      (change_map path (rightE (flip_orbit poly)))))
    (change_product (jet_const_mul (-1) (jet_mul c c))
      (change_map path (rightF (flip_orbit poly))))
  simp [h.1,Matrix.one_apply] at jet
  exact change_unique k jet

theorem Compose.commute_left_f (x : V) :
    dottedGenerator poly h (rightF (flip_orbit poly) x) =
      rightF (flip_orbit poly) (dottedGenerator poly h x) := by
  have law (u : ℂ) := rotate_f (flip_orbit poly) (flipSpin (P u)) x
  simp only [flip_entry,flip_action,sq] at law
  have k := generator_change poly h (rightF (flip_orbit poly) x)
  simp [law] at k
  have path := generator_change poly h x
  have b := h.2 0 1
  have d := h.2 1 1
  have jet := change_add (change_add
    (change_product (jet_mul b d)
      (change_map path (rightH (flip_orbit poly))))
    (change_product (jet_const_mul (-1) (jet_mul b b))
      (change_map path (rightE (flip_orbit poly)))))
    (change_product (jet_mul d d)
      (change_map path (rightF (flip_orbit poly))))
  simp [h.1,Matrix.one_apply] at jet
  exact change_unique k jet

#print axioms XuGap.Compose.commute_left_h
#print axioms XuGap.Compose.commute_left_e
#print axioms XuGap.Compose.commute_left_f
end XuGap
