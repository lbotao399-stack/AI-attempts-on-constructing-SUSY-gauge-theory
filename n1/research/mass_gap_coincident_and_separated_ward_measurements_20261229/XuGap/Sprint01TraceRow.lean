import XuGap.Sprint01SpinTrace

/-!
# Finite normalized spin contributions with continuous gauge weights

A component includes the full scalar coefficient multiplying a sink
and probe matrix unit. The two slots are in the checker's order.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

theorem scaledBlade {I : Type} (a b : Test I) (z : ℂ) :
    blade ![z • a,b] = z • blade ![a,b] := by
  have eq (u v : Test I) : blade ![u,v] = raw v (raw u 1) := by
    simp only [blade, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
      List.ofFn_zero, List.prod_cons, List.prod_nil, Function.comp_def, raw_apply,
      mul_one, one_mul, gen]
    rfl
  rw [eq, eq, map_smul, LinearMap.smul_apply, map_smul]

structure TraceRow (r : XuGap.ActualU1FiniteRegulator) (s : ℤ) where
  i : r.slots
  w : r.slots
  sep : w.1 ≠ i.1
  sink : SpinMatrix
  probe : SpinMatrix
  hs : Shape s sink
  hp : Shape 1 probe
  coeff : r.gaugeConfig → ℂ
  cont : Continuous coeff

variable {r : XuGap.ActualU1FiniteRegulator} {s : ℤ}

namespace TraceRow
variable (p : TraceRow r s)

def rows (U : r.gaugeConfig) : Fin 2 → Test r.slots := ![p.coeff U • unitRow p.i,unitRow p.w]

theorem continuousRows : Continuous p.rows := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact p.cont.smul continuous_const
  · exact continuous_const

def factor (T : SpinMatrix) := traceFactor T p.sink p.probe p.i.2.1 p.w.2.1

def value (T : SpinMatrix) (m : ℝ) := p.factor T * expectation r.beta m 2 p.rows

def mark (T : SpinMatrix) := p.factor T *
  ((∫ U, weightedMark r p.rows U ∂linkMeasure r.geometry.n) /
    denominator (n := r.geometry.n) r.beta 0)

theorem checkOrder (T : SpinMatrix) (m : ℝ) :
    p.value T m = Matrix.trace (T * (p.sink *
      spinEntry p.i.2.1 p.w.2.1 (expectation r.beta m 2 p.rows) * p.probeᵀ)) := by
  rw [traceUnit]
  rfl

theorem scaledWord (U : r.gaugeConfig) (m : ℝ) :
    fieldWord U m 2 (p.rows U) =
      p.coeff U * fieldWord U m 2 ![unitRow p.i,unitRow p.w] := by
  rw [← field_read, ← field_read, rows, scaledBlade, map_smul, smul_eq_mul]

variable (hν : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U)
include hν

theorem derivative (T : SpinMatrix) : HasDerivAt (p.value T) (p.mark T) 0 :=
  (physicalResponse r hν p.rows p.continuousRows).const_mul _

theorem vanishing {T : SpinMatrix} (ht : Shape s T) (sign : s = 1 ∨ s = -1) :
    p.value T 0 = 0 := by
  by_cases hh : p.factor T = 0
  · rw [value, hh, zero_mul]
  have same : signAt p.w = signAt p.i := traceParity ht p.hs p.hp _ _ sign hh
  have hz (U : r.gaugeConfig) :
      (gaugeDensity r.beta U:ℂ) * fieldWord U 0 2 (p.rows U) = 0 := by
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [hu]
    rw [scaledWord, (sinkPair r hν p.w p.i p.sep same U hu).1, mul_zero, mul_zero]
  simp only [value, expectation, numerator, hz, integral_zero, zero_div, mul_zero]

theorem markedSign {T : SpinMatrix} (ht : Shape s T) (sign : s = 1 ∨ s = -1) :
    p.mark T = p.factor T *
      ((∫ U, (gaugeDensity r.beta U:ℂ) * (p.coeff U * slotRead r U true [p.w,p.i])
        ∂linkMeasure r.geometry.n) / denominator (n := r.geometry.n) r.beta 0) := by
  by_cases hh : p.factor T = 0
  · rw [mark, hh, zero_mul, zero_mul]
  have same : signAt p.w = signAt p.i := traceParity ht p.hs p.hp _ _ sign hh
  have e (U : r.gaugeConfig) :
      weightedMark r p.rows U =
        (gaugeDensity r.beta U:ℂ) * (p.coeff U * slotRead r U true [p.w,p.i]) := by
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [weightedMark, hu]
    have h := ketDerivative U (blade (p.rows U))
    rw [ketIdentification r.geometry.even hu] at h
    simp_rw [field_read, scaledWord] at h
    exact congrArg ((gaugeDensity r.beta U:ℂ) * ·)
      (h.unique ((sinkPair r hν p.w p.i p.sep same U hu).2.1.const_mul _))
  simp only [mark, e]

end TraceRow
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.scaledBlade
#print axioms XuGap.Sprint01.TraceRow
#print axioms XuGap.Sprint01.TraceRow.rows
#print axioms XuGap.Sprint01.TraceRow.continuousRows
#print axioms XuGap.Sprint01.TraceRow.factor
#print axioms XuGap.Sprint01.TraceRow.value
#print axioms XuGap.Sprint01.TraceRow.mark
#print axioms XuGap.Sprint01.TraceRow.checkOrder
#print axioms XuGap.Sprint01.TraceRow.scaledWord
#print axioms XuGap.Sprint01.TraceRow.derivative
#print axioms XuGap.Sprint01.TraceRow.vanishing
#print axioms XuGap.Sprint01.TraceRow.markedSign
