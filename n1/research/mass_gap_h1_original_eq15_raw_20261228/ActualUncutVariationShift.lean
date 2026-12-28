import XuGap.ActualShiftCoreAlgebra

import XuGap.MeasureOrbit
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (p : EnergyCut (G.P 0) T.cut) {E r : ℝ} (he : 0<E)
variable (B : Module.End ℂ T.resolution.smooth) (z : ℂ)
variable (hSpin : ∀ x v,G.spin z (T.translate x v)=T.translate x (G.spin z v))

def actualUncutVariationOrigin {K : ℝ}
    (hBound : ∀ v:H,‖((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z) B (p.core he.le v):T.resolution.smooth)‖≤K*‖v‖) :
    H→L[ℂ] H := ((↑(Real.sqrt r):ℂ) •
      (T.resolution.smooth.subtype.comp ((oddDiff (G.spin z) B).comp (p.core he.le)))).mkContinuous K hBound

include hSpin in
omit [CompleteSpace H] in
theorem actualUncutVariation_shift {K : ℝ}
    (hBound : ∀ v:H,‖((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z) B (p.core he.le v):T.resolution.smooth)‖≤K*‖v‖)
    (x : Momentum) (v : H) :
    (((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z) (T.shiftCore x B) (p.core he.le v):T.resolution.smooth):H)=
      T.transport x (actualUncutVariationOrigin T G p he B z hBound) v := by
  have hc : p.core he.le (T.move (-x) v)=T.translate (-x) (p.core he.le v) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (T.U_cut (splitPosition (-x)) E).eq.symm v
  have hEq : oddDiff (G.spin z) (T.shiftCore x B)=T.shiftCore x (oddDiff (G.spin z) B) := by
    exact actualShiftCore_gradedAny T (G.spin z) B hSpin false x
  rw [hEq,T.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  change (↑(Real.sqrt r):ℂ) • T.move x (oddDiff (G.spin z) B (T.translate (-x) (p.core he.le v)):H)=
    T.move x ((↑(Real.sqrt r):ℂ) • (oddDiff (G.spin z) B (p.core he.le (T.move (-x) v)):H))
  rw [map_smul,hc]

include hSpin in
omit [CompleteSpace H] in
theorem actualUncutVariation_bound {K : ℝ} (hK : 0≤K)
    (hBound : ∀ v:H,‖((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z) B (p.core he.le v):T.resolution.smooth)‖≤K*‖v‖)
    (x : Momentum) (v : H) :
    ‖((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z) (T.shiftCore x B) (p.core he.le v):T.resolution.smooth)‖≤K*‖v‖ := by
  change ‖(((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z) (T.shiftCore x B) (p.core he.le v):T.resolution.smooth):H)‖≤_
  rw [actualUncutVariation_shift T G p he B z hSpin hBound]
  apply ContinuousLinearMap.le_of_opNorm_le
  exact (T.transport_bound _ _).trans (ContinuousLinearMap.opNorm_le_bound _ hK hBound)

include hSpin in
omit [CompleteSpace H] in
theorem actualUncutVariation_cont {K : ℝ}
    (hBound : ∀ v:H,‖((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z) B (p.core he.le v):T.resolution.smooth)‖≤K*‖v‖)
    (v : H) : Continuous (fun x:Momentum => (((↑(Real.sqrt r):ℂ) • oddDiff (G.spin z)
      (T.shiftCore x B) (p.core he.le v):T.resolution.smooth):H)) := by
  simp_rw [actualUncutVariation_shift T G p he B z hSpin hBound]
  exact T.transport_cont _ v

#print axioms XuGap.actualUncutVariationOrigin
#print axioms XuGap.actualUncutVariation_shift
#print axioms XuGap.actualUncutVariation_bound
#print axioms XuGap.actualUncutVariation_cont
end XuGap