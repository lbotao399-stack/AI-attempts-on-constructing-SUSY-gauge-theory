import SeaGeometry.Overlap
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Flattening a measured path list for the pointwise estimate. The outer and inner coefficients are multiplied before taking the counting norm. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n] {ι κ : Type*} (T : Roster n ι κ)

abbrev PairIx (ι κ : Type*) := Σ _i : ι, κ

def indices : Finset (PairIx ι κ) := T.roots.sigma T.within

def coeff (w : PairIx ι κ) := T.outer w.1 * T.inner w.1 w.2

def summand (U : Config n) (w : PairIx ι κ) : Row n :=
  coeff T w • ray (T.key w.1) (T.ways w.1 w.2) U

theorem flatten (U : Config n) :
    assembled T U = ∑ w ∈ indices T, summand T U w := by
  rw [indices,Finset.sum_sigma]
  simp only [summand,coeff,assembled,packet,Finset.sum_apply,Pi.smul_apply,
    Finset.smul_sum,smul_smul]

theorem summand_sq (U : Config n) (w : PairIx ι κ) :
    ‖col (summand T U w)‖ ^ 2 = ‖coeff T w‖^2 := by
  rw [summand,scaled_square,ray_unit,mul_one]

theorem coeff_sum {B : ℕ} {W a : ℝ} (h : Plan T B W a) :
    (∑ w ∈ indices T, ‖coeff T w‖^2) ≤ W * a := by
  rw [indices,Finset.sum_sigma]
  refine le_trans (Finset.sum_le_sum ?_) h.weight
  intro i hi
  simp only [coeff,norm_mul,mul_pow,← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (h.budget i hi)

#print axioms XuGap.SeaGeometry.PairIx
#print axioms XuGap.SeaGeometry.indices
#print axioms XuGap.SeaGeometry.coeff
#print axioms XuGap.SeaGeometry.summand
#print axioms XuGap.SeaGeometry.flatten
#print axioms XuGap.SeaGeometry.summand_sq
#print axioms XuGap.SeaGeometry.coeff_sum

end XuGap.SeaGeometry
