import XuGap.CenteredEquation
import XuGap.CrossedKernel

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Evaluating the two contractions on the original ket
-/

variable {I : Type} [Fintype I] [DecidableEq I]

def unitRow (i : I) : Test I := Pi.single i 1

theorem unit_expand (f : Test I) : ∑ i, f i • unitRow i = f := by
  funext j
  simp [sum_apply,unitRow,Pi.single_apply]

def probes (W : Ket I) (a : Bra I) : Test I := fun i => W (raw (unitRow i) a)

theorem probe_read (W : Ket I) (a : Bra I) (f : Test I) :
    W (raw f a) = f ⬝ᵥ probes W a := by
  calc
    _ = W (raw (∑ i, f i • unitRow i) a) := by rw [unit_expand]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,dotProduct,probes]

theorem kernel_read (H M N : Matrix I I ℂ) (W : Ket I) (a b : Bra I) :
    (∑ i, W (raw (H i ᵥ* M) a) * W (raw (unitRow i ᵥ* N) b)) =
      probes W a ⬝ᵥ ((Mᵀ * Hᵀ * N) *ᵥ probes W b) := by
  simp only [probe_read,unitRow,Matrix.single_one_vecMul]
  change ((H*M) *ᵥ probes W a) ⬝ᵥ (N *ᵥ probes W b) = _
  conv_rhs =>
    rw [← Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]

variable {n : ℕ} [NeZero n] {β : ℝ} {U : Config n}

theorem crossed_evaluation (ha : gaugeDensity β U ≠ 0) (a b : Bra (Slot n)) :
    (∑ i, original U (centered charge (chir i) a) * original U (remove (unitRow i) b)) =
    (∑ i, original U (remove (chir i) a) * original U (centered charge (unitRow i) b)) := by
  simp only [original_centered ha,original_remove ha,kernel_read,grading_transpose,
    crossed_kernel ha]

#print axioms XuGap.OriginalMeasure.Occupied.unit_expand
#print axioms XuGap.OriginalMeasure.Occupied.probe_read
#print axioms XuGap.OriginalMeasure.Occupied.kernel_read
#print axioms XuGap.OriginalMeasure.Occupied.crossed_evaluation

end XuGap.OriginalMeasure.Occupied
