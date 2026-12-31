import ChargeLimit.PushChart
import ChargeLimit.EquationDensity

/-! Explicit charts and the commutation of coarse and fine turns.
The other link in the pair is an unchanged Haar coordinate. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

lemma outsideFirst (e : Edge N) : spot true e ∉ range (slot false N) := other false e
lemma outsideLast (e : Edge N) : spot false e ∉ range (slot true N) := other true e

lemma join (r : Bool) (H : GaugeField (N*2)) (V : GaugeField N) (e : Edge N) :
    fill r H V (spot false e) * fill r H V (spot true e) = V e :=
  congrFun (links r H V) e

lemma first (H : GaugeField (N*2)) (V : GaugeField N) (e : Edge N) :
    fill false H V (spot false e) = V e * (H (spot true e))⁻¹ := by
  have h := join false H V e
  rw [away false H V _ (outsideFirst e)] at h
  exact eq_mul_inv_of_mul_eq h

lemma last (H : GaugeField (N*2)) (V : GaugeField N) (e : Edge N) :
    fill true H V (spot true e) = (H (spot false e))⁻¹ * V e := by
  have h := join true H V e
  rw [away true H V _ (outsideLast e)] at h
  exact eq_inv_mul_of_mul_eq h

theorem unique (r : Bool) (H : GaugeField (N*2)) (V : GaugeField N) (U : GaugeField (N*2))
    (h : fermionLinks U = V) (g : Haar.Away (slot r N) U H) : fill r H V = U := by
  subst V
  funext l
  by_cases hl : l ∈ range (slot r N)
  · obtain ⟨e,rfl⟩ := hl
    cases r
    · change fill false H (fermionLinks U) (spot false e) = _
      rw [first,← g _ (outsideFirst e)]
      exact mul_inv_cancel_right (U (spot false e)) (U (spot true e))
    change fill true H (fermionLinks U) (spot true e) = _
    rw [last,← g _ (outsideLast e)]
    exact inv_mul_cancel_left (U (spot false e)) (U (spot true e))
  exact (away r H _ _ hl).trans (g _ hl).symm

theorem commute (r : Bool) (e : Edge N) (a : Fin 3) (t : ℝ) (H : GaugeField (N*2))
    (V : GaugeField N) :
    fill r H (turn r e a t V) = flow r e a t (fill r H V) := by
  apply unique
  · rw [flow,Equation.transport,links]
  intro l hl
  have k : l ≠ spot r e := fun q => hl ⟨e,q.symm⟩
  rw [flow,untouched k,away _ _ _ _ hl]

end ChargeLimit.Push
