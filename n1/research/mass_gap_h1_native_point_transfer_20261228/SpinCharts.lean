import D4Bridge.ScalarOrbit
import D4Bridge.ChartQuartic

/-! Two explicit determinant-one matrices represent the two affine spinor charts. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
def chartMatrix (south : Bool) (z : ℂ) : Module.End ℂ WeylPair :=
  if south then spinColumn ![![z,1],![-1,0]] else spinColumn ![spinLine z,![0,1]]

theorem chart_unit (south : Bool) (z : ℂ) : unitSpin (chartMatrix south z) := by
  cases south <;> simp [unitSpin,chartMatrix,spinColumn_unit,spinLine]

theorem chart_north (z : ℂ) : chartMatrix false z (spinUnit 0) = spinLine z := by
  simp [chartMatrix,spinColumn_unit]

theorem chart_south (z : ℂ) : chartMatrix true z (spinUnit 0) = ![z,1] := by
  simp [chartMatrix,spinColumn_unit]

theorem chart_entry (s : Bool) (i j : Fin 2) :
    (∀ z, chartMatrix s z (spinUnit i) j = z) ∨
    (∀ z, chartMatrix s z (spinUnit i) j = chartMatrix s 0 (spinUnit i) j) := by
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [chartMatrix,spinColumn_unit,spinLine]

theorem entry_powers (s : Bool) (x : SpinEntry) :
    ∃ (a b : ℕ) (c : ℂ), ∀ z,
      spinEntry (chartMatrix s z) x = z^a * (conj z)^b * c := by
  obtain ⟨d,i,j⟩ := x
  have u : conj (spinUnit i) = spinUnit i := by
    ext j
    simp [spinUnit,Pi.single_apply]
  rcases chart_entry s i j with e | e
  · cases d
    · exact ⟨1,0,1,fun z => by simp [spinEntry,e]⟩
    · exact ⟨0,1,1,fun z => by simp [spinEntry,dottedMap,u,e]⟩
  · cases d
    · exact ⟨0,0,chartMatrix s 0 (spinUnit i) j,fun z => by simp [spinEntry,e z]⟩
    · exact ⟨0,0,conj (chartMatrix s 0 (spinUnit i) j),fun z => by
        simp [spinEntry,dottedMap,u,e z]⟩

theorem monomial_powers (s : Bool) (x : List SpinEntry) :
    ∃ (a b : ℕ) (c : ℂ), ∀ z,
      spinMonomial (chartMatrix s z) x = z^a * (conj z)^b * c := by
  induction x with
  | nil => exact ⟨0,0,1,fun z => by simp [spinMonomial]⟩
  | cons i w ih =>
    obtain ⟨a,b,c,h⟩ := entry_powers s i
    obtain ⟨p,q,r,k⟩ := ih
    refine ⟨a+p,b+q,c*r,fun z => ?_⟩
    change spinEntry _ i * spinMonomial _ w = _
    rw [h,k,pow_add,pow_add]
    ring

#print axioms XuGap.NativeSchwartz.chartMatrix
#print axioms XuGap.NativeSchwartz.chart_unit
#print axioms XuGap.NativeSchwartz.chart_north
#print axioms XuGap.NativeSchwartz.chart_south
#print axioms XuGap.NativeSchwartz.chart_entry
#print axioms XuGap.NativeSchwartz.entry_powers
#print axioms XuGap.NativeSchwartz.monomial_powers
end XuGap.NativeSchwartz
