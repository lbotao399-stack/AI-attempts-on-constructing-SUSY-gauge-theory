import ActualHardTwoParityCellSymbol432
import Mathlib.Tactic

/-! Exact actual hard2 one-coordinate linear interpolation identity
at BOTH physical parity positions, and actual hardDelta summation
collapse. The full exterior chain uses these local identities with
the original signed face wedge ordering; no native replay yet. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators

def actualHardInterp1Axis432 (p:HistMomentum)(i:Fin 4)(ε:HardResidue):ℂ:=
  if ε i=0 then 1 else (1+Complex.exp (Complex.I*p i))/2

def actualHardStepPhase432 (p:HistMomentum)(i:Fin 4)(ε:HardResidue):ℂ:=
  if ε i=0 then 1 else Complex.exp (Complex.I*p i)

theorem actualHardToggle_axis432 (ε:HardResidue)(i:Fin 4):
    hardToggle ε i i=if ε i=0 then 1 else 0:=by
  simp [hardToggle]

theorem actualHardToggle_other432 (ε:HardResidue)(i j:Fin 4)(h:j≠i):
    hardToggle ε i j=ε j:=by
  simp [hardToggle,h]

/-- Exact forward difference in each parity, including crossing of
the true positive hard cell link. q_i/2 in BOTH positions. -/
theorem actualHardInterpDelta432 (p:HistMomentum)(i:Fin 4)(ε:HardResidue):
    actualHardStepPhase432 p i ε*actualHardInterp1Axis432 p i (hardToggle ε i)-
      actualHardInterp1Axis432 p i ε=histQ p i/2:=by
  unfold actualHardStepPhase432 actualHardInterp1Axis432 histQ
  rw [actualHardToggle_axis432]
  by_cases he:ε i=0 <;> simp [he] <;> ring

/-- Actual hardDelta row has exactly its toggled and original
physical parity terms. This is the native cell cochain derivative,
not an independently assembled difference stencil. -/
theorem actualHardDelta_sum432 (p:HistMomentum)(i:Fin 4)(ε:HardResidue)
    (A:HardResidue→ℂ):
    (∑η:HardResidue,hardDelta p i ε η*A η)=
      actualHardStepPhase432 p i ε*A (hardToggle ε i)-A ε:=by
  classical
  unfold hardDelta actualHardStepPhase432
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp only [ite_mul,zero_mul,one_mul]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardInterpDelta432
#print axioms Step17Source.Occupied.HardTwo.actualHardDelta_sum432
