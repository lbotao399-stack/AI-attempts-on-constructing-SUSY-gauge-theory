import BoundaryWords.HalfWeight
import PairedWords.AdmitBasis

/-! Multiplication by a real half-density preserves the polynomial, support and gauge requirements of the positive form. -/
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

def halfFactor (a : Fin 4) (u : ℝ) (d : ℕ) (U : Config n) := Real.exp (-bulk a u d U)

def absorb (a : Fin 4) (u : ℝ) (d : ℕ) (P : Config n → Obs n) (U : Config n) :=
  (halfFactor a u d U:ℂ) • P U

theorem absorb_good (h : P ∈ Good n) (a : Fin 4) (u : ℝ) (d : ℕ) :
    absorb a u d P ∈ Good n := by
  have hc : Continuous (fun U : Config n => (halfFactor a u d U:ℂ)) :=
    Complex.continuous_ofReal.comp (bulk_cont _ _ _).neg.rexp
  have hg := good_mul (good_smul hc 1) h
  simpa only [Pi.mul_def,smul_mul_assoc,one_mul] using hg

theorem absorb_physical (h : Physical a P) (u : ℝ) (d : ℕ) :
    Physical a (absorb a u d P) := by
  refine ⟨absorb_good h.good a u d,fun U => (localized _).smul_mem _ (h.sites U),?_,?_⟩
  · intro U V e
    rw [absorb,absorb,halfFactor,halfFactor,h.links U V e,bulk_links e]
  · intro g U
    rw [absorb,absorb,halfFactor,halfFactor,h.gauge g,bulk_gauge,map_smul]

#print axioms BoundaryWords.halfFactor
#print axioms BoundaryWords.absorb
#print axioms BoundaryWords.absorb_good
#print axioms BoundaryWords.absorb_physical

end BoundaryWords
end
