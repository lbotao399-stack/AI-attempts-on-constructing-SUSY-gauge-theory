import TargetMagneticSupport.Frame

/-! A zero mode of the periodic overlap on a flat adjoint background is covariantly constant. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open YM.CF YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

theorem constant (U : GaugeField N) (u : ∀ i, periodicHopping U i ∈ unitary _)
    (c : ∀ i j, Commute (periodicHopping U i) (periodicHopping U j))
    (v : Component N → ℂ) (z : periodicOverlap U *ᵥ v = 0) :
    ∀ i, periodicHopping U i *ᵥ v = v := by
  let W := periodic U u
  have d : W.chir = onSpin gammaFive := chir_eq U u
  have j : W.H = onSpin gammaFive * periodicWilson U := by
    rw [WilsonFrame.H,d,wilson_eq]
  have e : (1:ℝ)/2 ≠ 0 := by norm_num
  rw [periodicOverlap,Matrix.smul_mulVec,← j,← d] at z
  have q := (smul_eq_zero.mp z).resolve_left e
  have g := congrArg (W.chir *ᵥ ·) q
  rw [Matrix.mulVec_mulVec,mul_add,mul_one,← mul_assoc,W.chirSq,one_mul,Matrix.mulVec_zero] at g
  exact fixed W c _ g

theorem invertible (U : GaugeField N) (u : ∀ i, periodicHopping U i ∈ unitary _)
    (c : ∀ i j, Commute (periodicHopping U i) (periodicHopping U j))
    (a : ∀ v : Component N → ℂ, (∀ i, periodicHopping U i *ᵥ v = v) → v = 0) :
    (periodicOverlap U).det ≠ 0 := by
  intro z
  obtain ⟨v,h,g⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  exact h (a v (constant U u c v g))

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.constant
#print axioms TargetMagneticSupport.invertible
