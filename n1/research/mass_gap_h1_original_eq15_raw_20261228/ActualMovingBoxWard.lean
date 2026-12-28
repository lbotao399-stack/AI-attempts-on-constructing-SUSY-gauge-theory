import XuGap.ActualUncutOddBand
import XuGap.ActualScaledSpinOdd
import XuGap.ActualMovingCore
import XuGap.MeasureOrbit
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (p : EnergyCut (G.P 0) T.cut) {E r : ℝ} (he : 0<E) (hr : 0<r)
variable (B : Module.End ℂ T.resolution.smooth) (Y : H→L[ℂ] H)
variable (hY : ∀ v:H, Y v=T.cut E (B (p.core he.le v)))

include hY in
theorem actualMovingBox_ofUncutWard (z : ℂ) {R K : ℝ} (hK : 0≤K)
    (x : Momentum)
    (hSym : ∀ y : Spatial, (T.shiftCore (r • (x+spaceVector y)) B).IsSymmetric)
    (hLoc : ∀ y w : Spatial, R<‖w-y‖ →
      Commute (oddDiff (G.spin z) (T.shiftCore (r • (x+spaceVector y)) B))
        (T.shiftCore (r • (x+spaceVector w)) B) ∧
      Commute (oddDiff ((G.spin z)*(G.spin z)) (T.shiftCore (r • (x+spaceVector y)) B))
        (T.shiftCore (r • (x+spaceVector w)) B))
    (hBound : ∀ y:Spatial,∀ v:H, ‖((↑(√r):ℂ) • oddDiff (G.spin z)
      (T.shiftCore (r • (x+spaceVector y)) B) (p.core he.le v):T.resolution.smooth)‖≤K*‖v‖)
    (hCont : ∀ v:H, Continuous (fun y:Spatial => (((↑(√r):ℂ) • oddDiff (G.spin z)
      (T.shiftCore (r • (x+spaceVector y)) B) (p.core he.le v):T.resolution.smooth):H)))
    {a : Fin 3→ℝ} (ha : ∀ i,0<a i) :
    ‖∫ y, boxKernel spatialKernel a 0 y • bandAct (G.scaledRealCut z p he hr) false (T.moving Y E r (x+spaceVector y))‖≤
      oddConstant R K K spatialKernel * √(a 0*a 1*a 2) := by
  let D (y : Spatial) := T.shiftCore (r • (x+spaceVector y)) B
  let O := actualUncutOddBand (G.spin z) D ((↑(√r):ℂ)) (p.core he.le) hK
    (G.spin_hermitian z) hSym hLoc hBound hCont
  let Q := G.scaledRealCut z p he hr
  have hProj (y : Spatial) : T.cut E * O.A y =
      Q * T.moving Y E r (x+spaceVector y)-T.moving Y E r (x+spaceVector y)*Q := by
    apply actualScaledSpin_project_odd G p he hr z (D y)
    · exact actualMoving_core T G p he B Y hY _
    · intro v
      rfl
  have hReg := T.moving_regular Y he.le r
  have hc : Continuous (fun y=>T.cut E*O.A y) := by
    simp_rw [hProj]
    have h := hReg.cont.comp (show Continuous (fun y:Spatial=>x+spaceVector y) from continuous_const.add spaceVector.continuous)
    exact (continuous_const.mul h).sub (h.mul continuous_const)
  have hBox := actualProjectedOdd_box O (T.cut E) (T.cut_band E).contraction hc ha
  have heq (y:Spatial) : bandAct Q false (T.moving Y E r (x+spaceVector y)) =
      descentPhase • (T.cut E*O.A y) := by
    rw [hProj]
    rfl
  change ‖∫ y, boxKernel spatialKernel a 0 y • bandAct Q false (T.moving Y E r (x+spaceVector y))‖≤_
  simp_rw [heq,smul_comm _ descentPhase]
  rw [integral_smul,norm_smul,descentPhase_norm,one_mul]
  exact hBox

#print axioms XuGap.actualMovingBox_ofUncutWard
end XuGap