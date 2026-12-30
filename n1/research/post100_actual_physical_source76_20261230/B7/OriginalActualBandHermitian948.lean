import OriginalActualBandOperatorIdentity948
import Mathlib.Topology.Instances.Matrix

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace OriginalActualCompletePathMatrix948
noncomputable section

theorem bandCoeff_star (k : ℕ) : star (bandCoeff k)=bandCoeff k := by
  induction k with
  | zero => simp [bandCoeff]
  | succ k ih => simp [bandCoeff,star_mul,star_div,star_neg,star_add,ih,mul_comm]

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
local instance : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra

omit [Nonempty n] in
theorem bandOperator_star (E : Matrix n n ℂ) (hE : star E=E) :
    star (bandOperator E)=bandOperator E := by
  unfold bandOperator
  rw [tsum_star]
  apply tsum_congr
  intro k
  rw [star_smul,bandCoeff_star,star_pow,hE]

theorem bandSign_star (W : Matrix n n ℂ) (hW : star W=W) (he : ‖W^2-1‖<1) :
    star (W*bandOperator (W^2-1))=W*bandOperator (W^2-1) := by
  have hE : star (W^2-1)=W^2-1 := by rw [star_sub,star_pow,hW,star_one]
  have hc : Commute W (W^2-1) := by
    unfold Commute SemiconjBy
    noncomm_ring
  rw [star_mul,bandOperator_star _ hE,hW]
  exact (bandOperator_commute W (W^2-1) hc he).eq.symm

theorem bandProjection_star (W : Matrix n n ℂ) (hW : star W=W) (he : ‖W^2-1‖<1) :
    star ((1/2:ℂ) • (1+W*bandOperator (W^2-1))) =
      (1/2:ℂ) • (1+W*bandOperator (W^2-1)) := by
  rw [star_smul,star_add,star_one,bandSign_star _ hW he]
  congr 1
  norm_num

end
end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.bandCoeff_star
#print axioms OriginalActualCompletePathMatrix948.bandOperator_star
#print axioms OriginalActualCompletePathMatrix948.bandSign_star
#print axioms OriginalActualCompletePathMatrix948.bandProjection_star
