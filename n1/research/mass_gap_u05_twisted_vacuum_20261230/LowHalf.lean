import TwistedVacuum.Edges

/-! The positive half and its matrix elements are independent of the seam on the cut axis. -/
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
variable {a μ : Fin 4} {x y : Site n}

theorem internal (hn : EvenBox n) (hx : low a x) (h : low a (advance x a)) : ¬ border a x := by
  intro hb
  rw [← reflect_at_plane hn hb] at h
  exact reflected_high hn hx h

omit [NeZero n] in
theorem dressed_plain (S : Axes) (U : Config n) (h : ¬ border a x) :
    dressed S U a x = adMatrix (U (x,a)) := by
  have e : (coord x a).val + 1 ≠ n := fun hn => h (Or.inr hn)
  simp [dressed,Magnetic.seamLink,spinSeam,e]

theorem low_edge (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (h : low a (advance x μ)) :
    dressed S (paste a U V) μ x = dressed (S.erase a) U μ x := by
  by_cases e : μ = a
  · subst μ
    have hb := internal hn hx h
    rw [dressed_plain _ _ hb,dressed_plain _ _ hb,paste_pos U V hx (fun z => hb z.2)]
  · simp [dressed,Magnetic.seamLink,e,paste_pos U V hx (fun z => e z.1)]

theorem low_motion (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (hy : low a y) (μ : Fin 4) :
    segment S (paste a U V) μ x y = segment (S.erase a) U μ x y := by
  unfold segment
  congr 1
  · split
    · rename_i e
      subst y
      rw [low_edge hn S U V hx hy]
    · rfl
  · split
    · rename_i e
      subst x
      rw [low_edge hn S U V hy hx]
    · rfl

theorem low_block (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (hy : low a y) :
    siteBlock x y (mixed S (paste a U V)) = siteBlock x y (mixed (S.erase a) U) := by
  rw [block_formula,block_formula]
  simp_rw [low_motion hn S U V hx hy]

#print axioms TwistedVacuum.internal
#print axioms TwistedVacuum.dressed_plain
#print axioms TwistedVacuum.low_edge
#print axioms TwistedVacuum.low_motion
#print axioms TwistedVacuum.low_block

end TwistedVacuum
end
