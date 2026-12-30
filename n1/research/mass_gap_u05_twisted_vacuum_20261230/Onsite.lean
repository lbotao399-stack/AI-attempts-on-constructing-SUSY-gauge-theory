import TwistedVacuum.Letters

/-! The mass and initial pairs match the physical order on the reflected side. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}

theorem reverse_pair (hn : EvenBox n) (a : Fin 4) (p b : Bool) (x : Site n) (c : Fin 3) :
    letter (physical hn a) (p,x,endSpin b,c) * letter (physical hn a) (p,x,startSpin b,c)
      = -onsite (physical hn a) p b x c := by
  apply eq_neg_of_add_eq_zero_left
  rw [onsite,(physical_filled hn a).car]
  rw [show contraction (p,x,endSpin b,c) (p,x,startSpin b,c) = 0 from by
    simp [contraction]]
  ext1 X
  rw [ContinuousLinearMap.smul_apply,zero_smul,ContinuousLinearMap.zero_apply]

theorem high_pair (hn : EvenBox n) (p b : Bool) (x : Lower n a) (c : Fin 3)
    (X : Carrier (Mode n a)) :
    onsite (physical hn a) p (!b) (reflect a x.val) c X =
      -(X * (smallPair (!p) b x c)ᴴ) := by
  have h := high_two hn p b x c X
  by_cases e : a.val < 2
  · simp only [reflectPair,left_index,right_index,if_pos e,neg_smul,one_smul,neg_neg] at h
    rw [reverse_pair,ContinuousLinearMap.neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h
  · simp only [reflectPair,left_index,right_index,if_neg e,one_smul] at h
    exact h

def sitePair (b : Bool) (x : Lower n a) (c : Fin 3) : Carrier (Mode n a) :=
  smallPair true b x c - smallPair false (!b) x c

def physicalPair (hn : EvenBox n) (a : Fin 4) (b : Bool) (x : Site n) (c : Fin 3) :=
  onsite (physical hn a) true b x c - onsite (physical hn a) false (!b) x c

theorem onsite_low (hn : EvenBox n) (b : Bool) (x : Lower n a) (c : Fin 3)
    (X : Carrier (Mode n a)) : physicalPair hn a b x.val c X = sitePair b x c * X := by
  rw [physicalPair,ContinuousLinearMap.sub_apply,low_pair hn _ _ x,low_pair hn _ _ x,
    sitePair,sub_mul]

theorem onsite_high (hn : EvenBox n) (b : Bool) (x : Lower n a) (c : Fin 3)
    (X : Carrier (Mode n a)) :
    physicalPair hn a b (reflect a x.val) c X = X * (sitePair b x c)ᴴ := by
  rw [physicalPair,ContinuousLinearMap.sub_apply,high_pair hn _ b x]
  have e := high_pair hn true (!b) x c X
  rw [Bool.not_not] at e
  rw [e,sitePair,Matrix.conjTranspose_sub,mul_sub,Bool.not_false,Bool.not_true]
  abel

#print axioms TwistedVacuum.reverse_pair
#print axioms TwistedVacuum.high_pair
#print axioms TwistedVacuum.sitePair
#print axioms TwistedVacuum.physicalPair
#print axioms TwistedVacuum.onsite_low
#print axioms TwistedVacuum.onsite_high

end TwistedVacuum
end
