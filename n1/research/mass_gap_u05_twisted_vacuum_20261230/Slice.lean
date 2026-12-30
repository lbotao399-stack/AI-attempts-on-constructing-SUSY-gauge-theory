import TwistedVacuum.Cell

/-! Coordinates for reflection through two planes between time slices. -/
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


omit [NeZero n] in
theorem by_coord {x y : Site n} (h : ∀ i, coord x i = coord y i) : x = y :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

theorem advance_self (x : Site n) (μ : Fin 4) :
    coord (advance x μ) μ = coord x μ + 1 := by
  fin_cases μ <;> simp [coord,advance]

theorem forward_val (x : Site n) (μ : Fin 4) :
    (coord (advance x μ) μ).val =
      if (coord x μ).val + 1 = n then 0 else (coord x μ).val + 1 := by
  rw [advance_self]
  cases n with
  | zero => exact (coord x μ).elim0
  | succ n =>
    rw [Fin.val_add_one]
    have : (Fin.last n).val = n := rfl
    split_ifs <;> omega

def reflect (a : Fin 4) (x : Site n) : Site n :=
  (if a=0 then x.1.rev else x.1,
   if a=1 then x.2.1.rev else x.2.1,
   if a=2 then x.2.2.1.rev else x.2.2.1,
   if a=3 then x.2.2.2.rev else x.2.2.2)

omit [NeZero n] in
theorem coord_reflect (a : Fin 4) (x : Site n) (μ : Fin 4) :
    coord (reflect a x) μ = if a = μ then (coord x μ).rev else coord x μ := by
  fin_cases μ <;> simp [reflect,coord]

omit [NeZero n] in
theorem reflect_twice (a : Fin 4) (x : Site n) : reflect a (reflect a x) = x := by
  apply by_coord
  intro i
  simp only [coord_reflect]
  split <;> simp

omit [NeZero n] in
theorem reflected_val (a : Fin 4) (x : Site n) :
    (coord (reflect a x) a).val = n - ((coord x a).val + 1) := by
  rw [coord_reflect, if_pos rfl, Fin.val_rev]

theorem reflect_transverse (x : Site n) {a μ : Fin 4} (h : a ≠ μ) :
    reflect a (advance x μ) = advance (reflect a x) μ := by
  apply by_coord
  intro ν
  by_cases e : μ = ν
  · subst ν
    simp only [coord_reflect,if_neg h,advance_self]
  · simp only [coord_reflect, advance_coord_other _ _ _ e]

theorem rev_step (a : Fin 4) (x : Site n) :
    advance (reflect a (advance x a)) a = reflect a x := by
  apply by_coord
  intro μ
  by_cases h : a = μ
  · subst μ
    apply Fin.ext
    simp only [forward_val,reflected_val]
    split_ifs <;> omega
  · simp only [coord_reflect,if_neg h,advance_coord_other _ _ _ h]

#print axioms TwistedVacuum.by_coord
#print axioms TwistedVacuum.advance_self
#print axioms TwistedVacuum.forward_val
#print axioms TwistedVacuum.reflect
#print axioms TwistedVacuum.coord_reflect
#print axioms TwistedVacuum.reflect_twice
#print axioms TwistedVacuum.reflected_val
#print axioms TwistedVacuum.reflect_transverse
#print axioms TwistedVacuum.rev_step

end TwistedVacuum
end
