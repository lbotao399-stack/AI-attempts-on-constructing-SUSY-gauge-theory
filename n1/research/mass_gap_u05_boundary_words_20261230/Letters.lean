import BoundaryWords.ColourNorm
import BoundaryWords.DifferenceNorm
import BoundaryWords.DegreeCost

/-! Each physical letter is either scalar or linear in the actual gluino slots, with volume-independent coefficient mass. -/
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
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01
variable [NeZero n] {x y : Site n} {U : Config n} {a : ℝ}

def letterSize : Letter → ℝ
  | .curv ds _ _ => (3:ℝ)^ds.length * 2
  | .gluino ds _ => (3:ℝ)^ds.length

theorem letterSize_nn (l : Letter) : 0 ≤ letterSize l := by
  cases l <;> simp only [letterSize] <;> positivity

theorem linear_factor (U : Config n) (x : Site n) (f : Factor) : factorAt U x f ∈ upTo n 1 := by
  rcases f with ⟨_ | _,a⟩
  · rw [factorAt,Algebra.algebraMap_eq_smul_one]
    exact (upTo _ _).smul_mem _ (degree_one _ _)
  · rw [factorAt,LatticeGap.row]
    exact Submodule.sum_mem (upTo n 1) fun i _ => (upTo _ _).smul_mem _ (degree_letter i)

theorem letter_bound (U : Config n) (x : Site n) (f : Factor) :
    weighted 1 (factorAt U x f) ≤ letterSize f.1 := by
  rcases f with ⟨l,b⟩
  cases l with
  | curv ds ρ σ =>
    rw [factorAt,weighted_const]
    exact colour_bound U ρ σ ds x b
  | gluino ds α =>
    rw [factorAt,LatticeGap.row]
    apply (weighted_sum _ _ _).trans
    simpa only [weighted_scale,weighted_letter,Real.sqrt_one,inv_one,mul_one] using
      spin_bound U ds (x,α,b)

theorem word_degree (a : ℝ) (U : Config n) (x : Site n) (l : List Factor) :
    polyAt a U x (LatticeGap.word l) ∈ upTo n l.length := by
  induction l with
  | nil => simpa [LatticeGap.word] using degree_one n 0
  | cons f l ih =>
    rw [LatticeGap.word,List.map_cons,List.prod_cons,map_mul,List.length_cons,add_comm]
    apply degree_product _ ih
    rw [polyAt,FreeAlgebra.lift_ι_apply]
    exact (upTo _ _).smul_mem _ (linear_factor _ _ _)

#print axioms BoundaryWords.letterSize
#print axioms BoundaryWords.letterSize_nn
#print axioms BoundaryWords.linear_factor
#print axioms BoundaryWords.letter_bound
#print axioms BoundaryWords.word_degree

end BoundaryWords
end
