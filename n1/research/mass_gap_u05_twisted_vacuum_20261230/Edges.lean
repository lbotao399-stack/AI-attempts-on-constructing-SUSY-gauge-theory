import TwistedVacuum.Seam

/-! Exact directed edge conditions when the row and the column lie on opposite halves. -/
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

omit [NeZero n] in
theorem reflected_high (hn : EvenBox n) (hx : low a x) : ¬ low a (reflect a x) := by
  simpa only [opposite hn,not_not] using hx

theorem out_cross (hn : EvenBox n) (hx : low a x) (hy : low a y) :
    y = advance (reflect a x) a ↔ y = x ∧ last a (reflect a x) := by
  have hh := reflected_high hn hx
  constructor
  · intro h
    have g : low a (advance (reflect a x) a) := h ▸ hy
    have hb : border a (reflect a x) := by
      by_contra hb
      exact hh ((next_same hb).mp g)
    rw [← reflect_at_plane hn hb,reflect_twice] at h
    exact ⟨h,hb.resolve_left (fun hm => hh (by unfold low; unfold middle at hm; omega))⟩
  · rintro ⟨e,h⟩
    rw [← reflect_at_plane hn (Or.inr h),reflect_twice,e]

theorem in_cross (hn : EvenBox n) (hx : low a x) (hy : low a y) :
    reflect a x = advance y a ↔ y = x ∧ middle a y := by
  have hh := reflected_high hn hx
  constructor
  · intro h
    have hb : border a y := by
      by_contra hb
      exact hh (h.symm ▸ (next_same hb).mpr hy)
    rw [← reflect_at_plane hn hb] at h
    have e := congrArg (reflect a) h
    rw [reflect_twice,reflect_twice] at e
    refine ⟨e.symm,hb.resolve_right ?_⟩
    have t := hn.twice
    unfold low at hy
    unfold last
    omega
  · rintro ⟨rfl,h⟩
    exact reflect_at_plane hn (Or.inl h)

theorem no_cross (hn : EvenBox n) (hx : low a x) (hy : low a y) (e : μ ≠ a) :
    y ≠ advance (reflect a x) μ ∧ reflect a x ≠ advance y μ := by
  have hh := reflected_high hn hx
  constructor
  · rintro rfl
    exact hh ((transverse_low _ e).mp hy)
  · intro h
    exact hh (h.symm ▸ (transverse_low _ e).mpr hy)

#print axioms TwistedVacuum.reflected_high
#print axioms TwistedVacuum.out_cross
#print axioms TwistedVacuum.in_cross
#print axioms TwistedVacuum.no_cross

end TwistedVacuum
end
