import LocalBounds.RightGenerators
/-! The right Casimir H²/4 + (EF + FE)/2 on the actual point fields.
The determinant-one identity proves commutation for every spin matrix.
The upper triangular curve differentiates the lowering operator on
a fixed highest weight vector, giving its Casimir eigenvalue. -/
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

def Compose.rightCasimir (poly : tensorOrbits A) : Module.End ℂ V :=
  (1/4:ℂ) • (rightH poly * rightH poly) +
    (1/2:ℂ) • (rightE poly * rightF poly + rightF poly * rightE poly)

theorem Compose.casimir_apply (x : V) :
    rightCasimir poly x = (1/4:ℂ) • rightH poly (rightH poly x) +
      (1/2:ℂ) • (rightE poly (rightF poly x) + rightF poly (rightE poly x)) := rfl

set_option maxHeartbeats 4500000 in
theorem Compose.casimir_commute (r : SL2) (x : V) :
    rightCasimir poly (A r x) = A r (rightCasimir poly x) := by
  have h : A r (rightCasimir poly x) =
      (dottedMatrix r 0 0 * dottedMatrix r 1 1 - dottedMatrix r 0 1 * dottedMatrix r 1 0)^2 •
        rightCasimir poly (A r x) := by
    simp only [casimir_apply,map_add,map_smul,rotate_h poly,rotate_e poly,rotate_f poly]
    module
  rw [h,dotted_determinant,one_pow,one_smul]

theorem Compose.raise_zero (h : ∀ u, A (curveE u) x = x) : rightE poly x = 0 := by
  have k := orbit_change poly curve_e_tangent x
  simp only [h] at k
  exact change_unique k (change_const _)

theorem Compose.diagonal_top {n : ℕ}
    (h : ∀ u, A (curveH u) x = conj (Complex.exp ((n:ℂ)*u)) • x) :
    rightH poly x = (n:ℂ) • x := by
  have k := orbit_change poly curve_h_tangent x
  simp only [h] at k
  have a : HasDerivAt (fun u : ℂ => Complex.exp ((n:ℂ)*u)) (n:ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (n:ℂ)).cexp
  have d := jet_star (jet_holo a)
  simp only [map_natCast] at d
  exact change_unique k (change_vector d x)

theorem Compose.raise_lower (h : ∀ u, A (curveE u) x = x) :
    rightE poly (rightF poly x) = rightH poly x := by
  have law (u : ℂ) : A (curveE u) (rightF poly x) =
      conj u • rightH poly x + rightF poly x := by
    rw [rotate_f poly,h,raise_zero poly h]
    simp [dottedMatrix,curveE]
  have k := orbit_change poly curve_e_tangent (rightF poly x)
  simp only [law] at k
  have d := change_add (change_vector (jet_star jet_id) (rightH poly x)) (change_const (rightF poly x))
  simp only [map_one,one_smul,add_zero] at d
  exact change_unique k d

theorem Compose.casimir_top (n : ℕ)
    (e : ∀ u, A (curveE u) x = x)
    (h : ∀ u, A (curveH u) x = conj (Complex.exp ((n:ℂ)*u)) • x) :
    rightCasimir poly x = ((n:ℂ)*(n+2)/4) • x := by
  rw [casimir_apply,raise_lower poly e,raise_zero poly e,map_zero,add_zero,diagonal_top poly h,
    map_smul,diagonal_top poly h]
  module

#print axioms XuGap.Compose.casimir_apply
#print axioms XuGap.Compose.casimir_commute
#print axioms XuGap.Compose.raise_zero
#print axioms XuGap.Compose.diagonal_top
#print axioms XuGap.Compose.raise_lower
#print axioms XuGap.Compose.casimir_top
end XuGap
