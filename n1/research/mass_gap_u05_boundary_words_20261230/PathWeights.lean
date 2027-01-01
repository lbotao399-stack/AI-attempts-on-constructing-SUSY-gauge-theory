import BoundaryWords.Endpoint
import BoundaryWords.Marks

/-! At any point of the path, writing the weight as a symmetric gauge insertion and two real half factors removes the whole scalar. -/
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

def reweight (β u : ℝ) (d : ℕ) (s : ℝ) (U : Config n) :=
  Real.exp ((s-1) * actionCut β β u d U)

theorem reweight_mark (a : Fin 4) (β u : ℝ) (d : ℕ) (s : ℝ) :
    SymmetricMark (n:=n) a (reweight β u d s) :=
  exp_mark (cut_mark _ _ _ _) _

theorem bulk_scale (a : Fin 4) (s u : ℝ) (d : ℕ) (U : Config n) :
    bulk a (s*u) d U = s * bulk a u d U := by
  rw [bulk,bulk]
  ring

theorem path_factor (a : Fin 4) (β u : ℝ) (d : ℕ) (s : ℝ) (U : Config n) :
    ThermalWords.factor β β u d U * tiltFactor (surface a u d) s U =
      (scalar U u:ℂ) * ((reweight β u d s U:ℂ) * (pairFactor a (s*u) d U:ℂ)) := by
  let A := actionCut β β u d U
  have e : Real.log (scalar U u) - A + s * surface a u d U =
      Real.log (scalar U u) + ((s-1)*A + (-bulk a (s*u) d (mirror a U) + -bulk a (s*u) d U)) := by
    unfold A
    rw [cut_split a,bulk_scale,bulk_scale]
    ring
  rw [ThermalWords.factor,tiltFactor,residualAction,actionChange,sub_self,zero_mul,zero_add,
    reweight,pairFactor,halfFactor,halfFactor,← Complex.ofReal_mul,← Real.exp_add,e,
    Real.exp_add,Real.exp_log (scalar_pos _ _),Real.exp_add,Real.exp_add]
  simp only [Complex.ofReal_mul,A]

#print axioms BoundaryWords.reweight
#print axioms BoundaryWords.reweight_mark
#print axioms BoundaryWords.bulk_scale
#print axioms BoundaryWords.path_factor

end BoundaryWords
end
