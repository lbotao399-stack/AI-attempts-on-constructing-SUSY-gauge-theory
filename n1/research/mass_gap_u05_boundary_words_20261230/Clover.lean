import BoundaryWords.Fundamental

/-! Every microscopic curvature component is bounded uniformly in the volume, field and position. The four clover leaves are kept with their original signs. -/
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

theorem link_unit (U : Config n) (x : Site n) (s : Step) : ‖edge U x s‖ = 1 := by
  unfold edge
  split <;> simp only [norm_star,unitFund]

theorem loop_bound (U : Config n) (x : Site n) (w : List Step) : ‖holonomy U x w‖ ≤ 1 := by
  induction w generalizing x with
  | nil => simp [holonomy]
  | cons s w ih =>
    rw [holonomy]
    apply (norm_mul_le _ _).trans
    rw [link_unit,one_mul]
    exact ih _

theorem clover_bound (U : Config n) (x : Site n) (ρ σ : Fin 4) :
    ‖clover U x ρ σ‖ ≤ 1 := by
  have a : ‖(1/8:ℂ)‖ = 1/8 := by norm_num
  rw [clover,norm_smul,a]
  have b : ∀ l, ‖holonomy U x l - star (holonomy U x l)‖ ≤ 2 := by
    intro l
    apply (norm_sub_le _ _).trans
    rw [norm_star]
    linarith [loop_bound U x l]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => b (cloverLeaves ρ σ j)))
    (by norm_num)).trans
  norm_num

theorem curvature_bound (U : Config n) (x : Site n) (ρ σ : Fin 4) (b : Fin 3) :
    ‖(curvatureCoord U x ρ σ b : ℂ)‖ ≤ 2 := by
  have e : ‖physicalGenerator b * clover U x ρ σ‖ ≤ 1/2 := by
    apply (norm_mul_le _ _).trans
    rw [physicalGenerator,norm_smul,unitColor,mul_one,show ‖(-1/2:ℂ)‖ = 1/2 by norm_num]
    exact mul_le_of_le_one_right (by norm_num) (clover_bound _ _ _ _)
  rw [Complex.norm_real,Real.norm_eq_abs,curvatureCoord,abs_mul,abs_neg,abs_of_pos (by norm_num)]
  linarith [trace_two (physicalGenerator b * clover U x ρ σ)]

#print axioms BoundaryWords.link_unit
#print axioms BoundaryWords.loop_bound
#print axioms BoundaryWords.clover_bound
#print axioms BoundaryWords.curvature_bound

end BoundaryWords
end
