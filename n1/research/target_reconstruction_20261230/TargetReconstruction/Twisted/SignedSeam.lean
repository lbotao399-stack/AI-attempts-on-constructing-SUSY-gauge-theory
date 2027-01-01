import TargetReconstruction.Statements.AuxiliaryTwistSplit
import TargetReconstruction.Auxiliary.Symmetries
import TargetReconstruction.Auxiliary.SeamMove
import TargetReconstruction.Twisted.Hopping

/-! Hermiticity, charge conjugation and the seam change of variables for all axis signs. -/

namespace TargetReconstruction.Step05
open Matrix Paper SeamMove
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace SignedSeam

variable {N : ℕ+} (s : Fin 4 → Bool) (U : GaugeField N)

private lemma hop_t (i : Fin 4) :
    (signedHopping s U i)ᵀ = star (signedHopping s U i) := by
  unfold signedHopping
  split
  · exact hop_transpose _ _ _
  ext ⟨x,a,c⟩ ⟨y,b,d⟩
  have r : (starRingEnd ℂ) (adjoint (U (y,i)) d c) = adjoint (U (y,i)) d c :=
    adjoint_real _ _ _
  simp only [transpose_apply, star_eq_conjTranspose, conjTranspose_apply, periodicHopping, of_apply]
  by_cases e : b = a <;> split_ifs <;> simp [Matrix.one_apply, e, r]

private lemma spin_hop_eq (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    onSpin A * signedHopping s U i = signedHopping s U i * onSpin A := by
  unfold signedHopping
  split
  · exact spin_hop _ _ _ _
  · exact spin_periodicHopping _ _ _

private lemma spin_star_eq (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    onSpin A * star (signedHopping s U i) = star (signedHopping s U i) * onSpin A := by
  simpa only [transpose_mul, spin_transpose, transpose_transpose, hop_t] using
    (congrArg transpose (spin_hop_eq s U Aᵀ i)).symm

/-- Both the adjoint and the transpose exchange the forward and backward hops. -/
private lemma intertwine (i : Fin 4) (B C : Matrix (Fin 4) (Fin 4) ℂ)
    (h : B * C = -(C * gamma i)) :
    let T := signedHopping s U i
    (1 - (1/2:ℝ) • (star T + T) + (1/2:ℝ) • (star T - T) * onSpin B) * onSpin C =
      onSpin C * (1 - (1/2:ℝ) • (T + star T) + onSpin (gamma i) * ((1/2:ℝ) • (T - star T))) := by
  dsimp only
  rw [add_mul, mul_add, mul_assoc, spin_mul, h, spin_neg, ← mul_assoc, spin_mul]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, mul_neg, spin_hop_eq, spin_star_eq]
  module

private lemma self :
    star (signedHermitian s U) = signedHermitian s U := by
  have hg (i : Fin 4) : star (onSpin (N:=N) (gamma i)) = onSpin (gamma i) := by
    rw [← spin_is, YM.CF.Lat.spin_adj]
    congr 1
    exact YM.CF.gammaAdj i
  have hf : star (onSpin (N:=N) gammaFive) = onSpin gammaFive := five_hermitian
  unfold signedHermitian
  simp only [star_mul, hf, hg, star_add, star_neg, star_one, star_sum, star_sub, star_smul,
    star_trivial, star_star, mul_add, mul_neg, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul, ← mul_add]
  apply intertwine
  have e : gammaFive * gamma i = -(gamma i * gammaFive) := YM.CF.gradingSwap i
  rw [e, neg_neg]

private lemma skew :
    (onSpin chargeConj * (onSpin gammaFive * signedHermitian s U))ᵀ =
      -(onSpin chargeConj * (onSpin gammaFive * signedHermitian s U)) := by
  have ht (i : Fin 4) : (star (signedHopping s U i))ᵀ = signedHopping s U i := by
    rw [← hop_t, transpose_transpose]
  rw [signedHermitian, ← mul_assoc (onSpin gammaFive), spin_mul, five_sq, spin_one, one_mul,
    transpose_mul, spin_transpose, charge_skew, spin_neg, mul_neg]
  simp only [transpose_add, transpose_neg, transpose_one, transpose_sum, transpose_sub,
    transpose_smul, transpose_mul, hop_t, ht, spin_transpose, add_mul, mul_add, neg_mul,
    mul_neg, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul, ← mul_add]
  exact intertwine s U i _ _ (gamma_charge i)

end SignedSeam

theorem signedSymmetries : SignedSymmetries := by
  intro N s U
  unfold signedMoved
  split
  · constructor
    · rw [star_mul, star_mul, row_star, SignedSeam.self, mul_assoc]
    rw [← flip_apply, ← flip_spin chargeConj, ← flip_spin gammaFive, ← map_mul, ← map_mul,
      flip_apply, transpose_mul, transpose_mul, SignedSeam.skew]
    simp only [rowSign, diagonal_transpose, neg_mul, mul_neg, mul_assoc]
  · exact ⟨SignedSeam.self s U, SignedSeam.skew s U⟩

namespace SignedSeam
variable {N : ℕ+}

/-- The Gaussian and its trace factor transform together under the row sign. -/
private lemma subst_heat (H : FieldOp N) (h : IsSelfAdjoint H) (u : ℝ) :
    subst (rowSign N) (heatState (onSpin chargeConj) (onSpin gammaFive) H u) =
      heatState (onSpin chargeConj) (onSpin gammaFive) (SeamMove.flip N H) u := by
  have hc : Continuous (SeamMove.flip N) := by
    simp only [show ⇑(SeamMove.flip N) = fun A => rowSign N * A * rowSign N from funext flip_apply]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hf (f : ℝ → ℝ) : SeamMove.flip N (cfc f H) = cfc f (SeamMove.flip N H) :=
    StarAlgHomClass.map_cfc (SeamMove.flip N) f _ (Matrix.finite_real_spectrum.continuousOn _)
      hc h (by rw [IsSelfAdjoint, ← map_star, h.star_eq])
  have ht (f : ℝ → ℝ) : trace (cfc f (SeamMove.flip N H)) = trace (cfc f H) := by
    rw [← hf, flip_apply, trace_mul_cycle, row_sq, one_mul]
  unfold heatState
  rw [ht, map_smul, gaussian_subst, show (rowSign N)ᵀ = rowSign N from diagonal_transpose _,
    ← flip_apply, map_mul, flip_spin, map_smul, map_add, map_one, map_mul, flip_spin, hf]

end SignedSeam

theorem signedSeamMove : SignedSeamMove := by
  intro N u m s U _
  have hm : berezin (gaussianOn (m • onSpin chargeConj) *
      heatState (onSpin chargeConj) (onSpin gammaFive) (signedMoved s U) u) =
      berezin (gaussianOn (m • onSpin chargeConj) *
        heatState (onSpin chargeConj) (onSpin gammaFive) (signedHermitian s U) u) := by
    unfold signedMoved
    split
    · have e := berezin_subst (rowSign N) (gaussianOn (m • onSpin chargeConj) *
        heatState (onSpin chargeConj) (onSpin gammaFive) (signedHermitian s U) u)
      rw [row_det, one_mul, map_mul, SignedSeam.subst_heat _ (SignedSeam.self s U),
        gaussian_subst, show (rowSign N)ᵀ = rowSign N from diagonal_transpose _,
        ← flip_apply, map_smul, flip_spin, flip_apply] at e
      exact e
    · rfl
  change _ * berezin (gaussianOn _) = berezin (gaussianOn _ * _)
  rw [hm, heatState, mul_smul_comm, map_smul berezin, smul_eq_mul, signedWeight,
    signedOperator, Complex.coe_smul, mul_add, mul_smul_comm, mul_one, gaussian_add]

end
end TargetReconstruction.Step05
