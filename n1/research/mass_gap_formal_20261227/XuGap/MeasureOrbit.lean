import XuGap.RestSpace
import XuGap.MeasureColumn
import XuGap.BandActions
import XuGap.NullChart

/-!
# The compressed translated orbit of a centered measurement

The first variation is insensitive to the vacuum subtraction.
The whole input column is used in the spatial box estimate.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D}
  {P : ℝ → H →L[ℂ] H} {E K r R : ℝ}
  {A : Momentum → H →L[ℂ] H}
  (p : EnergyCut (S.P 0) P) (he : 0 < E) (hr : 0 < r)

omit [CompleteSpace H] in
theorem Superalgebra.realCut_commute (z : ℂ) : Commute (S.scaledRealCut z p he hr) (P E) := by
  apply ContinuousLinearMap.ext
  intro x
  have hc : p.core he.le (P E x) = p.core he.le x := Subtype.ext (p.idem _ he.le x)
  change (↑(√r) : ℂ) • (S.spin z (p.core he.le (P E x)) : H) =
    P E ((↑(√r) : ℂ) • (S.spin z (p.core he.le x) : H))
  rw [hc,map_smul,S.spin_preserve z p he (p.core_fixed he.le x)]

structure MeasurementOrbit (g : Grading D) (p : EnergyCut (S.P 0) P)
    (he : 0 < E) (hr : 0 < r) (R K : ℝ) (A : Momentum → H →L[ℂ] H) where
  center : ℂ
  localRead : Momentum → ReadingFamily S g r R K
  realize : ∀ x y, A (x + spaceVector y) =
    compressed (P E) ((localRead x).read y).op - center • P E
  deriv : ∀ z x, HasLineDerivAt ℝ A
    (translationAction (S.scaledRealCut z p he hr * S.scaledRealCut z p he hr) (A x)) x
    ((2:ℝ) • nullChart z)

variable {p he hr} (a : MeasurementOrbit g p he hr R K A)
  (hk : 0 ≤ K) (hu : r*E ≤ 1) (z : ℂ)

theorem MeasurementOrbit.change (x : Momentum) (y : Spatial) :
    (a.localRead x).measured p he hr hk hu z y =
      S.scaledRealCut z p he hr * A (x + spaceVector y) -
        A (x + spaceVector y) * S.scaledRealCut z p he hr := by
  rw [ReadingFamily.measured,LocalReading.project,a.realize,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,(S.realCut_commute p he hr z).eq,sub_sub_sub_cancel_right]

include a hk hu in
theorem MeasurementOrbit.box (w : WardCore S g) (h : RegularBand A)
    {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) (x : Momentum) :
    ‖∫ y, boxKernel spatialKernel b 0 y •
      bandAct (S.scaledRealCut z p he hr) false (A (x + spaceVector y))‖ ≤
      measurementCost z K R * √(b 0 * b 1 * b 2) := by
  have ht : Continuous ((a.localRead x).measured p he hr hk hu z) := by
    have hc : Continuous (fun y => A (x + spaceVector y)) :=
      h.cont.comp (continuous_const.add spaceVector.continuous)
    simp_rw [show (a.localRead x).measured p he hr hk hu z =
      fun y => S.scaledRealCut z p he hr * A (x + spaceVector y) -
        A (x + spaceVector y) * S.scaledRealCut z p he hr from funext (a.change hk hu z x)]
    exact (continuous_const.mul hc).sub (hc.mul continuous_const)
  have hd (y : Spatial) : bandAct (S.scaledRealCut z p he hr) false (A (x + spaceVector y)) =
      descentPhase • (a.localRead x).measured p he hr hk hu z y := by
    rw [a.change hk hu]
    rfl
  simp_rw [hd,smul_comm _ descentPhase]
  rw [integral_smul,norm_smul,descentPhase_norm,one_mul]
  exact (a.localRead x).box w p he hr hk hu z ht hb

#print axioms XuGap.Superalgebra.realCut_commute
#print axioms XuGap.MeasurementOrbit.change
#print axioms XuGap.MeasurementOrbit.box

end XuGap
