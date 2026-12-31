import SeaDisk.Mobius
import SeaDisk.Oriented
import SeaDisk.Rescale

/-! Each coefficient at additive fugacity is the gauge weight times the actual Grassmann insertion divided by its factorial. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}
open Finset
variable {j : ℕ}

def pairWeight (β : ℝ) (U : Config n) (j : ℕ) :=
  (gaugeDensity β U:ℂ) * berezin U 0 (bilinear n ^ j)

def sourceDensity (β : ℝ) (U : Config n) :=
  ∑ j ∈ range (pairCount n+1), C (pairWeight β U j/(j.factorial:ℂ)) * X^j

theorem source_density_value (β : ℝ) (U : Config n) (z : ℂ) :
    (sourceDensity β U).eval z = (gaugeDensity β U:ℂ) * bare (overlap U + z • (1 : Op n)) := by
  rw [sourceDensity,eval_finset_sum,additive_expansion,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X,pairWeight]
  ring

theorem source_coeff (β : ℝ) (U : Config n) (h : j ≤ pairCount n) :
    (sourceDensity β U).coeff j = pairWeight β U j/(j.factorial:ℂ) := by
  rw [sourceDensity,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq',sum_ite_eq,mem_range,Nat.lt_succ_of_le h,ite_true]

theorem source_lift (β : ℝ) (U : Config n) :
    sourceDensity β U = fugacityLift (pairCount n) (density β U) := by
  apply mass_segment_ext
  intro t p _
  have e : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)+t ≠ 0)
  rw [source_density_value,lift_value (density_degree β U) e,density_value,
    additive_operator U e,scale_bare,mul_left_comm]

#print axioms SeaDisk.pairWeight
#print axioms SeaDisk.sourceDensity
#print axioms SeaDisk.source_density_value
#print axioms SeaDisk.source_coeff
#print axioms SeaDisk.source_lift

end SeaDisk
end
