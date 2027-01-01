import ActualPortColorBasisOverlap432

/-! Complete native Wilson-frame and admissible overlap operators
under the same constant unitary color change. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator Matrix Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}{K n:Type*}[Group K][Fintype n][DecidableEq n][Nonempty n]

theorem actualPortColorChangeWilson432 (P:UNI n)(R S:K→* UNI n)
    (h:∀g,(S g).val=twist P (R g).val)
    (U:RLink N K)(cut:Site N) :
    twist (actualPortColorChange432 N P) (frame R U cut).H0=(frame S U cut).H0 := by
  unfold WilsonFrame.H0 WilsonFrame.inc WilsonFrame.lap WilsonFrame.diff
  simp only [map_add,map_neg,map_one,map_sum,map_sub,map_smul,map_star,map_mul]
  change -1 + ∑ i, (1 - (1/2:ℝ) •
      (twist (actualPortColorChange432 N P) (shift R U cut i) +
        star (twist (actualPortColorChange432 N P) (shift R U cut i))) +
      twist (actualPortColorChange432 N P) (spin N n (gammaOp i)) *
      ((1/2:ℝ) • (twist (actualPortColorChange432 N P) (shift R U cut i) -
        star (twist (actualPortColorChange432 N P) (shift R U cut i))))) = _
  simp only [actualPortColorChangeShift432 P R S h U cut,actualPortColorChangeSpin432 P]
  rfl

theorem actualPortColorChangeHermitian432 (P:UNI n)(R S:K→* UNI n)
    (h:∀g,(S g).val=twist P (R g).val)
    (U:RLink N K)(cut:Site N) :
    twist (actualPortColorChange432 N P) (frame R U cut).H=(frame S U cut).H := by
  unfold WilsonFrame.H
  rw [map_mul,actualPortColorChangeWilson432 P R S h U cut]
  change twist (actualPortColorChange432 N P) (spin N n grading)*_ = _
  rw [actualPortColorChangeSpin432]
  rfl

theorem actualPortColorChangeFullOverlap432 (P:UNI n)(R S:K→* UNI n)
    (h:∀g,(S g).val=twist P (R g).val)
    (U:RLink N K)(cut:Site N)(hs:Safe (frame R U cut).H) :
    twist (actualPortColorChange432 N P) (frame R U cut).overlap=(frame S U cut).overlap := by
  unfold WilsonFrame.overlap
  simp only [map_smul,map_add,map_one,map_mul]
  rw [actualPortColorChangePolar432 _ _ hs,actualPortColorChangeHermitian432 P R S h U cut]
  change (1/2:ℝ) • (1+twist (actualPortColorChange432 N P) (spin N n grading)*_) = _
  rw [actualPortColorChangeSpin432]
  rfl

end
end Paper
#print axioms Paper.actualPortColorChangeWilson432
#print axioms Paper.actualPortColorChangeHermitian432
#print axioms Paper.actualPortColorChangeFullOverlap432
