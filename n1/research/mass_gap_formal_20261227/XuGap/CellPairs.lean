import XuGap.MeshLimit
import XuGap.EnumerateWaves

/-!
# Both external legs of a bounded measurement

Take ordered pairs of cells, preserving the sign of momentum transfer
and the two projection factors. The uniform bound has no factor
depending on the size of the partition.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E r : ℝ} (b : BandGrid E) (S : JointSpectrum H) (Y : H →L[ℂ] H)

abbrev BandGrid.pairs (n : ℕ) := (b.q n).range × (b.q n).range

def BandGrid.freq (r : ℝ) (n : ℕ) (i : b.pairs n) :=
  r • jointVector i.1.val - r • jointVector i.2.val

def BandGrid.coeff (n : ℕ) (i : b.pairs n) :=
  S.read (cellSymbol (b.q n) E i.1) * Y * S.read (cellSymbol (b.q n) E i.2)

def BandGrid.waves (r : ℝ) :=
  enumerateWaves (b.freq r) (b.coeff S Y)

theorem BandGrid.radius (he : 0 ≤ E) (hr : 0 ≤ r) (n i : ℕ) :
    ‖(b.waves S Y r).freq n i‖ ≤ 4*(r*E) := by
  apply enumerateWaves_mem (b.freq r) (b.coeff S Y) {x | ‖x‖ ≤ 4*(r*E)}
  · change ‖(0:Momentum)‖ ≤ _
    rw [norm_zero]
    positivity
  · intro m j
    have ht (t : (b.q m).range) : ‖r • jointVector t.val‖ ≤ r*(2*E) := by
      rw [norm_smul,Real.norm_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left ((jointVector_norm _).trans
        (mul_le_mul_of_nonneg_left (b.tag _ t) (by norm_num))) hr
    exact (norm_sub_le _ _).trans ((add_le_add (ht j.1) (ht j.2)).trans_eq (by ring))

theorem BandGrid.expand (r : ℝ) (n : ℕ) (x : Momentum) :
    (b.waves S Y r).eval n (fun p => offsetPhase p x) =
    S.stepWave (b.q n) E (r • x) * Y * S.stepWave (b.q n) E (r • (-x)) := by
  rw [BandGrid.waves,enumerateWaves_eval,S.step_expand,S.step_expand,Fintype.sum_prod_type]
  simp only [BandGrid.freq,BandGrid.coeff,phase_product,scaled_phase,Finset.sum_mul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (translationWave _ _) (translationWave _ _)]

theorem BandGrid.contract (r : ℝ) (n : ℕ) (x : Momentum) :
    ‖(b.waves S Y r).eval n (fun p => offsetPhase p x)‖ ≤ ‖Y‖ := by
  rw [b.expand]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (S.step_contract _ _ _)).trans
      ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (S.step_contract _ _ _))))

#print axioms XuGap.BandGrid.radius
#print axioms XuGap.BandGrid.expand
#print axioms XuGap.BandGrid.contract

end XuGap
