import BoundaryWords.Reading
import ThermalWords.AdjustedPath

/-! The surface endpoint uses the exact heat scalar with both interior factors. The residual stays inside the starting measure. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder

theorem match_factor (a : Fin 4) (β u : ℝ) (d : ℕ) (U : Config n) :
    factor β β u d U * tiltFactor (surface a u d) 1 U =
      (scalar U u:ℂ) * (pairFactor a u d U:ℂ) := by
  rw [ThermalWords.factor,tiltFactor,residualAction,actionChange,sub_self,zero_mul,zero_add,cut_split a,
    one_mul,pairFactor,halfFactor,halfFactor,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Real.exp_add,← Real.exp_add]
  congr 1
  rw [show Real.log (scalar U u) - (bulk a u d U + bulk a u d (mirror a U) +
      surface a u d U) + surface a u d U =
      Real.log (scalar U u) + (-bulk a u d (mirror a U) + -bulk a u d U) by ring,
    Real.exp_add,Real.exp_log (scalar_pos _ _)]

def surfaceRead (a : Fin 4) (β u : ℝ) (d : ℕ) (P : Config n → Obs n) :=
  moment β (surface a u d) (nearby β β u d P) 1

theorem surface_end (hn : EvenBox n) (a : Fin 4) (β u : ℝ) (d : ℕ) (P : Config n → Obs n) :
    surfaceRead a β u d P =
      linkRead β (fun U => readAt true (P U) U u 0 * (pairFactor a u d U:ℂ)) := by
  have e (U : Config n) := measured_exact (box_even hn) zero_lt_one (P U) U u
  simp only [adjusted_zero] at e
  simp only [surfaceRead,moment,nearby,readAt,e,softValue,ThermalWords.Tested,mul_assoc,match_factor]

#print axioms BoundaryWords.match_factor
#print axioms BoundaryWords.surfaceRead
#print axioms BoundaryWords.surface_end

end BoundaryWords
end
