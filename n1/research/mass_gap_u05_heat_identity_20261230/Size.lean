import ThermalWords.PolynomialBound
import LatticeDag.Compact

/-! A bound shared by all gauge configurations and all Dirac kernels in the unit ball. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {P Q : Config n → Obs n} {B C : ℝ}

def Tested (P : Config n → Obs n) (U : Config n) (S : Op n) :=
  berezinOf (charge*S) (P U)

structure Size (P : Config n → Obs n) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  point : ∀ U S, ‖S‖ ≤ 1 → ‖Tested P U S‖ ≤ B
  sub : ∀ U S T, ‖S‖ ≤ 1 → ‖T‖ ≤ 1 →
    ‖Tested P U S - Tested P U T‖ ≤ B * ‖S-T‖

theorem Size.add (p : Size P B) (q : Size Q C) : Size (P+Q) (B+C) := by
  have e (U : Config n) S : Tested (P+Q) U S = Tested P U S + Tested Q U S := map_add _ _ _
  constructor
  · exact add_nonneg p.nonneg q.nonneg
  · intro U S hS
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (p.point U S hS) (q.point U S hS))
  · intro U S T hS hT
    rw [e,e,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p.sub U S T hS hT) (q.sub U S T hS hT))

theorem Size.factor (p : Size P B) (f : Config n → ℂ) (hc : 0 ≤ C) (hf : ∀ U, ‖f U‖ ≤ C) :
    Size (fun U => f U • P U) (C*B) := by
  have e (U : Config n) S :
      Tested (fun U => f U • P U) U S = f U * Tested P U S := map_smul _ _ _
  constructor
  · exact mul_nonneg hc p.nonneg
  · intro U S hS
    rw [e,norm_mul]
    exact mul_le_mul (hf U) (p.point U S hS) (norm_nonneg _) hc
  · intro U S T hS hT
    rw [e,e,← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul (hf U) (p.sub U S T hS hT) (norm_nonneg _) hc

#print axioms ThermalWords.Tested
#print axioms ThermalWords.Size
#print axioms ThermalWords.Size.add
#print axioms ThermalWords.Size.factor

end ThermalWords
end
