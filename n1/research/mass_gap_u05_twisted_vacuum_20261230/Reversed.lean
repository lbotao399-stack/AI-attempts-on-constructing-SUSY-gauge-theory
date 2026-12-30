import TwistedVacuum.LowHalf

/-! High interior links pull back directly or with reversed orientation. -/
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
theorem reflected_eq (a : Fin 4) (x y : Site n) :
    reflect a y = reflect a x ↔ y = x := (Function.Involutive.injective (reflect_twice a)).eq_iff

theorem forward_reflect (e : μ ≠ a) (x y : Site n) :
    reflect a y = advance (reflect a x) μ ↔ y = advance x μ := by
  rw [← reflect_transverse _ e.symm,reflected_eq]

theorem backward_reflect (a : Fin 4) (x y : Site n) :
    reflect a y = advance (reflect a x) a ↔ x = advance y a := by
  constructor
  · intro h
    rw [← reflected_eq a (advance y a) x]
    apply (advancePerm a).injective
    exact h.symm.trans (rev_step a y).symm
  · rintro rfl
    exact (rev_step a y).symm

theorem opposite_tangent (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (e : μ ≠ a) :
    dressed S (paste a U V) μ (reflect a x) = dressed (S.erase a) V μ x := by
  simp only [dressed,Magnetic.seamLink,spinSeam,paste_tangent U V _ _ e,
    if_neg (reflected_high hn hx),reflect_twice,coord_reflect,if_neg e.symm,
    Finset.mem_erase,Ne,e,not_false_eq_true,true_and]

theorem opposite_normal (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (hy : low a y) (h : x = advance y a) :
    dressed S (paste a U V) a (reflect a x) = star (dressed (S.erase a) V a y) := by
  subst x
  have h₁ := internal hn hy hx
  have h₂ : ¬ border a (reflect a (advance y a)) := (back_inside hn h₁).1
  rw [dressed_plain _ _ h₂,dressed_plain _ _ h₁,
    paste_neg U V (reflected_high hn hx) (fun z => h₂ z.2),mirror_normal]
  change adMatrix (V (back a (back a y),a))⁻¹ = _
  rw [back_twice,adjoint_inverse]

#print axioms TwistedVacuum.reflected_eq
#print axioms TwistedVacuum.forward_reflect
#print axioms TwistedVacuum.backward_reflect
#print axioms TwistedVacuum.opposite_tangent
#print axioms TwistedVacuum.opposite_normal

end TwistedVacuum
end
