import TwistedVacuum.Slice

/-! The entrance, exit and interiors of the two halves on an even lattice. -/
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


structure EvenBox (n : ℕ) : Prop where
  size : 4 ≤ n
  twice : 2 * (n / 2) = n

abbrev low (a : Fin 4) (x : Site n) : Prop := (coord x a).val < n / 2

abbrev middle (a : Fin 4) (x : Site n) : Prop := (coord x a).val + 1 = n / 2

abbrev last (a : Fin 4) (x : Site n) : Prop := (coord x a).val + 1 = n

abbrev border (a : Fin 4) (x : Site n) : Prop := middle a x ∨ last a x

abbrev hinge (a : Fin 4) (l : Link n) : Prop := l.2 = a ∧ border a l.1

def back (a : Fin 4) (x : Site n) : Site n := reflect a (advance x a)

theorem next_interior (hn : EvenBox n) {a : Fin 4} {x : Site n} (hb : border a x) :
    ¬ border a (advance x a) := by
  obtain ⟨h,t⟩ := hn
  unfold border middle last at *
  rw [forward_val]
  split <;> omega

theorem next_same {a : Fin 4} {x : Site n} (hb : ¬ border a x) :
    low a (advance x a) ↔ low a x := by
  unfold border middle last at hb
  unfold low
  rw [forward_val]
  split <;> omega

omit [NeZero n] in
theorem opposite (hn : EvenBox n) (a : Fin 4) (x : Site n) : low a (reflect a x) ↔ ¬ low a x := by
  have h := hn.twice
  unfold low
  rw [reflected_val]
  omega

theorem back_twice (a : Fin 4) (x : Site n) : back a (back a x) = x := by
  unfold back
  rw [rev_step, reflect_twice]

theorem back_advance (a : Fin 4) (x : Site n) : advance (back a x) a = reflect a x :=
  rev_step a x

theorem back_border (hn : EvenBox n) {a : Fin 4} {x : Site n} (hb : border a x) :
    back a x = x := by
  have h := hn.twice
  apply by_coord
  intro μ
  by_cases e : a = μ
  · subst μ
    unfold back
    apply Fin.ext
    rw [reflected_val,forward_val]
    unfold border middle last at hb
    split <;> omega
  · simp only [back,coord_reflect,if_neg e,advance_coord_other _ _ _ e]

theorem back_inside (hn : EvenBox n) {a : Fin 4} {x : Site n} (hb : ¬ border a x) :
    ¬ border a (back a x) ∧ (low a (back a x) ↔ ¬ low a x) := by
  constructor
  · intro h
    have e := back_border hn h
    rw [back_twice] at e
    exact hb (e.symm ▸ h)
  · rw [back,opposite hn,next_same hb]

theorem reflect_at_plane (hn : EvenBox n) {a : Fin 4} {x : Site n} (hb : border a x) :
    reflect a x = advance x a := by
  have e := back_advance a x
  rw [back_border hn hb] at e
  exact e.symm

#print axioms TwistedVacuum.EvenBox
#print axioms TwistedVacuum.low
#print axioms TwistedVacuum.middle
#print axioms TwistedVacuum.last
#print axioms TwistedVacuum.border
#print axioms TwistedVacuum.hinge
#print axioms TwistedVacuum.back
#print axioms TwistedVacuum.next_interior
#print axioms TwistedVacuum.next_same
#print axioms TwistedVacuum.opposite
#print axioms TwistedVacuum.back_twice
#print axioms TwistedVacuum.back_advance
#print axioms TwistedVacuum.back_border
#print axioms TwistedVacuum.back_inside
#print axioms TwistedVacuum.reflect_at_plane

end TwistedVacuum
end
