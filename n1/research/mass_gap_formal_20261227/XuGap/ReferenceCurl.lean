import XuGap.DaggerScalar
import XuGap.RowExpansion

/-!
# The reference curl of the current and its conjugate

The one reference law in the point multiplet implies the corresponding
law for the transposed current. No second primitive is postulated here.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V τ : Type*} [AddCommGroup V] [Module ℂ V]

theorem spinEval_basis (A : Fin 2 → V) (i : Fin 2) :
    spinEval (spinUnit i) A = A i := spinColumn_unit A i

theorem HookFrame.reference {R : HookFrame V} {B : V} {c : ℂ} (hc : c ≠ 0)
    (h : R.d 1 0 (R.bar 0 (R.J 0 0)) - R.d 0 0 (R.bar 0 (R.J 1 0)) =
      R.bar 1 ((-2*c) • B)) :
    R.curlAt c (spinUnit 0) (spinUnit 1) B := by
  have e : currentCoefficient c * (-2*c) = 1 := by
    rw [mul_left_comm,coefficient_cancel hc]
    norm_num
  simp only [HookFrame.curlAt,HookFrame.firstRow,HookFrame.q,HookFrame.p,HookFrame.j,spinEval_basis]
  rw [map_smul,map_smul,← smul_sub,h,map_smul,smul_smul,e,one_smul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {L : V →ₛₗ[starRingEnd ℂ] V}

theorem PointMultiplet.reference_right (F : PointMultiplet G V τ) (hc : F.cX ≠ 0) :
    F.rightHook.curlAt F.cX (spinUnit 0) (spinUnit 1) F.Bstar :=
  HookFrame.reference hc F.curl_eq

theorem FieldDagger.curl_star (h : FieldDagger F L) :
    F.deriv 0 1 (F.Q 0 (F.J 0 0)) - F.deriv 0 0 (F.Q 0 (F.J 0 1)) =
      F.Q 1 ((-2*conj F.cX) • L F.Bstar) := by
  have m := congrArg L F.curl_eq
  simp only [map_sub,h.derivative,h.current_bar,map_smul,map_smulₛₗ,
    h.even_bar F.hEven,map_mul,map_neg,map_ofNat] at m
  rw [map_smul]
  apply smul_right_injective V adjointPhase_ne
  dsimp only
  rw [smul_sub,smul_comm adjointPhase]
  exact m

theorem FieldDagger.reference_left (h : FieldDagger F L) (hc : F.cX ≠ 0) :
    F.leftHook.curlAt (conj F.cX) (spinUnit 0) (spinUnit 1) (L F.Bstar) :=
  HookFrame.reference ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hc) h.curl_star

#print axioms XuGap.spinEval_basis
#print axioms XuGap.HookFrame.reference
#print axioms XuGap.PointMultiplet.reference_right
#print axioms XuGap.FieldDagger.curl_star
#print axioms XuGap.FieldDagger.reference_left
end XuGap
