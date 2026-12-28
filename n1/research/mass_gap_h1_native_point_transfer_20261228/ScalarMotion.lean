import D4Bridge.ScalarColumn
import D4Bridge.StationaryZero

/-! An axial Lorentz transformation changes the FZ scalar at most by a constant. The vacuum and cyclicity fix that constant. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (A : SpinMultiplet C B R) {s : V} (sc : PointScalar F s)

include A sc in
theorem scalar_stationary (g : Λ) (i j : Fin 2) :
    F.deriv i j (A.act g s - s) = 0 := by
  have q : F.Q i (A.act g s) = F.Q i s := by
    let x := B.matrix g⁻¹ (spinUnit i)
    have h := (A.left g x s).symm.trans (transformed_column A sc g x)
    have r : B.matrix g x = spinUnit i := by
      change (B.matrix g * B.matrix g⁻¹) _ = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    have t : spinEval (spinUnit i) F.Q = F.Q i := spinColumn_unit F.Q i
    rwa [r,t] at h
  have b : F.bar j (A.act g s) = 0 := by
    let z := dottedMap (B.matrix g⁻¹) (spinUnit j)
    have h := A.right g z s
    have r : dottedMap (B.matrix g) z = spinUnit j := by
      have e := B.row_mul g g⁻¹ (0,spinUnit j)
      rw [mul_inv_cancel,B.row_one] at e
      exact (congrArg Prod.snd e).symm
    have t : F.rightHook.q (spinUnit j) = F.bar j := spinColumn_unit F.bar j
    rw [r,t,sc.polar_closed,map_zero] at h
    exact h.symm
  apply smul_right_injective V (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [← F.mixed]
  simp [q,b,sc.closed]

variable (par : testParity C) (det : slotDetection C)

include par det A sc in
theorem scalar_fixed (g : Λ) : A.act g s = s := by
  have p (a b : J.resolution.smooth) :
      C.point s a b = C.point s (Z.fields.grade.core a) (Z.fields.grade.core b) := by
    rw [point_grade par]
    have h : C.partForm a b false s + C.partForm a b true s = C.partForm a b false s :=
      C.even_entry sc.even a b
    rw [add_eq_left.mp h,sub_zero]
    exact h
  apply sub_eq_zero.mp
  refine stationary_zero det (point_even par det ?_) (scalar_stationary A sc g) ?_
  · intro a b
    change C.formAt a b (A.act g s - s) = C.formAt _ _ (A.act g s - s)
    rw [map_sub,map_sub]
    change C.point _ a b - C.point _ a b = C.point _ _ _ - C.point _ _ _
    rw [p a b]
    congr 1
    have e (x : J.resolution.smooth) : Z.fields.grade.core (Z.action.transform g x) =
        Z.action.transform g (Z.fields.grade.core x) := Subtype.ext (Z.gradedMotion g x)
    rw [← Z.action.transform_inv g a,← Z.action.transform_inv g b,e,e,← A.point,← A.point,p]
  · have e : Z.action.transform g Z.fields.vacuum = Z.fields.vacuum := Subtype.ext (Z.fixed g)
    have r := A.point g s Z.fields.vacuum Z.fields.vacuum
    rw [e] at r
    exact (map_sub (C.formAt _ _) _ _).trans (sub_eq_zero.mpr r.symm)

#print axioms XuGap.NativeSchwartz.scalar_stationary
#print axioms XuGap.NativeSchwartz.scalar_fixed
end XuGap.NativeSchwartz
