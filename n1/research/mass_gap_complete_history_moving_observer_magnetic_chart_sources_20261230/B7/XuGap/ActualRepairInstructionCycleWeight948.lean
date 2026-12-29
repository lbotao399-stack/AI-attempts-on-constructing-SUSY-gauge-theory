import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic

/-! Literal original November (118.3) four-colour cyclic
position-deletion weight on a true finite displacement cycle.
No uniform proper-colouring replacement. Fuel is the number of
remaining positions and only ensures total recursion. The actual
positive normalizer follows from the constructive insertion proof
in the original source; no conditional independence theorem here. -/
noncomputable section
namespace XuGap.ActualRepairInstructionCycleWeight948
open scoped BigOperators

def openProper : List (Fin 4)→Bool
  | [] => true
  | [_] => true
  | x::y::xs => (x != y) && openProper (y::xs)

def cyclicProper (w:List (Fin 4)):Bool:=
  match w.head?,w.getLast? with
  | some a,some b => openProper w && (a != b)
  | _,_ => false

def cyclicWeightFuel : ℕ→List (Fin 4)→ℕ
  | 0,_ => 0
  | k+1,w =>
      if !cyclicProper w then 0 else
      if w.length=2 then 2 else
        ∑ i∈Finset.range w.length,cyclicWeightFuel k (w.eraseIdx i)

def cyclicWeight (w:List (Fin 4)):ℕ:=cyclicWeightFuel w.length w

def cycleWeight (n:ℕ)(q:Fin n→Fin 4):ℝ:=
  (cyclicWeight (List.ofFn q):ℝ)

def cycleTotal (n:ℕ):ℝ:=∑ q:Fin n→Fin 4,cycleWeight n q

def cycleProbability (n:ℕ)(q:Fin n→Fin 4):ℝ:=
  cycleWeight n q/cycleTotal n

theorem cycle_weight_nonnegative (n:ℕ)(q:Fin n→Fin 4):
    0≤cycleWeight n q:=by
  unfold cycleWeight
  exact Nat.cast_nonneg _

theorem cycle_probability_nonnegative (n:ℕ)(q:Fin n→Fin 4):
    0≤cycleProbability n q:=by
  unfold cycleProbability
  exact div_nonneg (cycle_weight_nonnegative n q)
    (Finset.sum_nonneg fun q _=>cycle_weight_nonnegative n q)

theorem cycle_probability_unit (n:ℕ)(h:cycleTotal n≠0):
    ∑ q:Fin n→Fin 4,cycleProbability n q=1:=by
  unfold cycleProbability
  rw [←Finset.sum_div,←cycleTotal,div_self h]

end XuGap.ActualRepairInstructionCycleWeight948
end
#print axioms XuGap.ActualRepairInstructionCycleWeight948.cycle_weight_nonnegative
#print axioms XuGap.ActualRepairInstructionCycleWeight948.cycle_probability_unit
