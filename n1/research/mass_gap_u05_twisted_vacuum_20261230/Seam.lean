import TwistedVacuum.SiteBlock
import TwistedVacuum.Reads

/-! On a cut link the comparison of the spin and color seams is a diagonal unit sign. -/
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
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

def seamCoeff (S : Axes) (a : Fin 4) (k : Bool) (c : Fin 3) : ℝ :=
  if a ∈ S then thermalSign a k c else 1

def diagonal (S : Axes) (a : Fin 4) (k : Bool) : ColorM :=
  Matrix.diagonal (fun c => (seamCoeff S a k c : ℂ))

theorem diagonal_A (S : Axes) (a : Fin 4) (k : Bool) : diagonal (S.erase a) a k = 1 := by
  ext i j
  simp [diagonal,seamCoeff,Matrix.diagonal_apply,Matrix.one_apply]

theorem diagonal_P {S : Axes} {a : Fin 4} (ha : a ∈ S) (k : Bool) (c : Fin 3) :
    diagonal S a k c c = thermalSign a k c := by
  simp [diagonal,seamCoeff,ha]

theorem diagonal_star (S : Axes) (a : Fin 4) (k : Bool) :
    star (diagonal S a k) = diagonal S a k := by
  ext i j
  by_cases e : i = j <;> simp [Matrix.star_apply,diagonal,Matrix.diagonal_apply,e,Ne.symm]

theorem middle_color (hn : EvenBox n) (a : Fin 4) (S : Axes) (U V : Config n) {x : Site n}
    (h : middle a x) : dressed S (paste a U V) a x = 1 := by
  have hn' : (coord x a).val + 1 ≠ n := by
    have ht := hn.twice
    have hl := hn.size
    unfold middle at h
    omega
  simp [dressed,Magnetic.seamLink,spinSeam,hn',paste_border U V (Or.inl h),adjoint_one]

theorem last_color (a : Fin 4) (S : Axes) (U V : Config n) {x : Site n} (h : last a x) :
    dressed S (paste a U V) a x = parity true • diagonal S a true := by
  have he := paste_border U V (Or.inr h)
  unfold last at h
  ext i j
  by_cases ha : a ∈ S <;>
    simp [dressed,Magnetic.seamLink,spinSeam,h,he,adjoint_one,diagonal,seamCoeff,
      thermalSign,color_diag,parity,ha,Matrix.diagonal_apply,Matrix.one_apply]

#print axioms TwistedVacuum.seamCoeff
#print axioms TwistedVacuum.diagonal
#print axioms TwistedVacuum.diagonal_A
#print axioms TwistedVacuum.diagonal_P
#print axioms TwistedVacuum.diagonal_star
#print axioms TwistedVacuum.middle_color
#print axioms TwistedVacuum.last_color

end TwistedVacuum
end
