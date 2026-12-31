import PairedWords.Dual
import PairedWords.Baryon

/-! A nonzero odd observable in every filled representation. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {F : Fermions (Slot n) A}

omit [NormedAlgebra ℂ A] in
theorem first_peel (D X Y Z : A) :
    ac D (X * Y * Z) = ac D X * Y * Z - X * ac D Y * Z + X * Y * ac D Z := by
  unfold ac
  noncomm_ring

omit [NormedAlgebra ℂ A] in
theorem second_peel (D X Y : A) :
    D * (X * Y) - (X * Y) * D = ac D X * Y - X * ac D Y := by
  unfold ac
  noncomm_ring

theorem visible {f d : Fin 3 → A} (h : ∀ j k, ac (d j) (f k) = if j = k then 1 else 0)
    (l : A →L[ℂ] ℂ) (hl : l 1 = 1) : f 0 * f 1 * f 2 ≠ 0 := by
  intro e
  have p := first_peel (d 0) (f 0) (f 1) (f 2)
  rw [e,h,h,h] at p
  have q : f 1 * f 2 = 0 := by simpa [ac] using p.symm
  have s := second_peel (d 1) (f 1) (f 2)
  rw [q,h,h] at s
  have z : f 2 = 0 := by simpa using s.symm
  have t := h 2 2
  rw [z,if_pos rfl] at t
  have m : (0:A) = 1 := by simpa [ac] using t
  have u := congrArg l m
  rw [map_zero,hl] at u
  exact zero_ne_one u

theorem triple_nonzero (hf : Filled F occupation) (b : Bool) (x : Lower n a)
    (i : Fin 4) (U : Config n) : ordered F b (triple x i) U ≠ 0 := by
  rw [triple_value]
  exact visible (dual_contact F hf b x.val i) F.vacuum hf.normalized

#print axioms PairedWords.first_peel
#print axioms PairedWords.second_peel
#print axioms PairedWords.visible
#print axioms PairedWords.triple_nonzero

end PairedWords
end
