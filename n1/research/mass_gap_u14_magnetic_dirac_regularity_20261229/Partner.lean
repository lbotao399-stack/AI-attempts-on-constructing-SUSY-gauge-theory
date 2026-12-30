import Regularity.Lower

/-!
# Symmetry of the two complex coordinates of a quaternionic matrix entry
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open scoped ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {W : Submodule ℂ H} {F G : H →ₗ[ℂ] H} {J : H → H} {x y : H} {r t : ℝ}


structure Partner (W : Submodule ℂ H) (J : H → H) : Prop where
  square : ∀ x, J (J x) = -x
  anti : ∀ x y, ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ
  stable : ∀ x ∈ W, J x ∈ W

structure RealForm (J : H → H) (F : H →ₗ[ℂ] H) : Prop where
  hermitian : ∀ x y, conj ⟪x,F y⟫_ℂ = ⟪y,F x⟫_ℂ
  commute : ∀ x, F (J x) = J (F x)

structure Lines (W : Submodule ℂ H) (J : H → H) (x y : H) : Prop where
  left : x ∈ W
  right : y ∈ W
  un : ‖x‖ = 1
  vn : ‖y‖ = 1
  uv : ⟪y,x⟫_ℂ = 0
  uj : ⟪y,J x⟫_ℂ = 0

theorem Partner.flip (p : Partner W J) (x y : H) :
    ⟪J x,y⟫_ℂ = -conj ⟪x,J y⟫_ℂ := by
  rw [←p.anti,p.square,inner_neg_right,neg_neg]

theorem RealForm.flip (p : RealForm J F) (a : Partner W J) (x y : H) :
    ⟪J x,F y⟫_ℂ = -conj ⟪x,F (J y)⟫_ℂ := by
  rw [a.flip,p.commute]

theorem RealForm.twice (p : RealForm J F) (a : Partner W J) (x y : H) :
    ⟪J x,F (J y)⟫_ℂ = conj ⟪x,F y⟫_ℂ := by
  rw [p.commute,a.anti]

theorem RealForm.real (p : RealForm J F) (x : H) :
    ⟪x,F x⟫_ℂ = ((⟪x,F x⟫_ℂ).re:ℂ) :=
  (Complex.conj_eq_iff_re.mp (p.hermitian x x)).symm

theorem RealForm.cross (p : RealForm J F) (a : Partner W J) (x : H) :
    ⟪x,F (J x)⟫_ℂ = 0 := by
  have e := p.flip a x x
  rw [p.hermitian] at e
  have t : ⟪J x,F x⟫_ℂ = 0 := by
    have w : (2:ℂ)*⟪J x,F x⟫_ℂ = 0 := by
      rw [two_mul,←sub_neg_eq_add,←e,sub_self]
    exact (mul_eq_zero.mp w).resolve_left two_ne_zero
  rw [←p.hermitian,t,map_zero]

theorem Lines.left_orthogonal (l : Lines W J x y) : ⟪x,y⟫_ℂ = 0 := by
  rw [←inner_conj_symm,l.uv,map_zero]

theorem Lines.right_orthogonal (l : Lines W J x y) (a : Partner W J) :
    ⟪x,J y⟫_ℂ = 0 := by
  rw [←inner_conj_symm,a.flip,l.uj,map_zero,neg_zero,map_zero]

#print axioms XuGap.MagneticGrid.Regularity.Partner
#print axioms XuGap.MagneticGrid.Regularity.RealForm
#print axioms XuGap.MagneticGrid.Regularity.Lines
#print axioms XuGap.MagneticGrid.Regularity.Partner.flip
#print axioms XuGap.MagneticGrid.Regularity.RealForm.flip
#print axioms XuGap.MagneticGrid.Regularity.RealForm.twice
#print axioms XuGap.MagneticGrid.Regularity.RealForm.real
#print axioms XuGap.MagneticGrid.Regularity.RealForm.cross
#print axioms XuGap.MagneticGrid.Regularity.Lines.left_orthogonal
#print axioms XuGap.MagneticGrid.Regularity.Lines.right_orthogonal

end XuGap.MagneticGrid.Regularity
