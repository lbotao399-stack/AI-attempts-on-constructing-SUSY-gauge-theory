import XuGap.ActualU2PfaffianCongruence
import XuGap.ActualU1SignScalarU01
import Mathlib.Analysis.Normed.Ring.InfiniteSum
namespace XuGap.ActualU2PfaffianBinomial
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open Finset HasAntidiagonal ActualFiniteSU2OverlapU01 ActualU1SignScalarU01
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
abbrev Mat := Matrix I I ℂ

def binMatrix (Z:Mat (I:=I)) : Mat (I:=I) := ∑' k:ℕ, (signCoeff k:ℂ) • Z^k

theorem binMatrix_abs_summable (Z:Mat (I:=I)) (h:‖Z‖<1) :
    Summable (fun k:ℕ=>‖(signCoeff k:ℂ) • Z^k‖) := by
  apply (summable_geometric_of_lt_one (norm_nonneg Z) h).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k
  rw [norm_smul,Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c_norm k)).trans (norm_pow_le _ _)

theorem binMatrix_square_mul (Z:Mat (I:=I)) (h:‖Z‖<1) : binMatrix Z * binMatrix Z * (1-Z)=1 := by
  have hs := binMatrix_abs_summable Z h
  unfold binMatrix
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  have he (k:ℕ) : (∑ p ∈ antidiagonal k, ((signCoeff p.1:ℂ) • Z^p.1)*((signCoeff p.2:ℂ) • Z^p.2))=Z^k := by
    calc
      _ = ∑ p ∈ antidiagonal k, ((signCoeff p.1 * signCoeff p.2:ℝ):ℂ) • Z^k := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add,mem_antidiagonal.mp hp]
        push_cast
        rfl
      _ = ((∑ p ∈ antidiagonal k, signCoeff p.1*signCoeff p.2:ℝ):ℂ) • Z^k := by
        push_cast
        rw [sum_smul]
      _ = _ := by rw [c_conv]; simp
  simp_rw [he]
  exact geom_series_mul_neg Z h

/-- The binomial functional calculus preserves the exact bilinear adjoint
relation, without replacing the transpose by a Hermitian adjoint. -/
theorem binMatrix_bilinear (C Z:Mat (I:=I)) (h:‖Z‖<1) (hz:Zᵀ*C=C*Z) :
    (binMatrix Z)ᵀ*C=C*binMatrix Z := by
  have hs := (binMatrix_abs_summable Z h).of_norm.hasSum
  let s : Set (Mat (I:=I)) := {B | Bᵀ*C=C*B}
  have hc : IsClosed s := isClosed_eq (continuous_id.matrix_transpose.mul continuous_const) (continuous_const.mul continuous_id)
  apply hc.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro t
  change (∑ k ∈ t, (signCoeff k:ℂ) • Z^k)ᵀ*C=C*(∑ k ∈ t, (signCoeff k:ℂ) • Z^k)
  rw [Matrix.transpose_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.transpose_smul,Matrix.transpose_pow,smul_mul_assoc,mul_smul_comm]
  congr 1
  have hsk : SemiconjBy C Z Zᵀ := hz.symm
  exact (hsk.pow_right k).symm

theorem binMatrix_congr_to_C (C Z:Mat (I:=I)) (h:‖Z‖<1) (hz:Zᵀ*C=C*Z) :
    (binMatrix Z)ᵀ*(C*(1-Z))*binMatrix Z=C := by
  let B := binMatrix Z
  have hb : Bᵀ*C=C*B := binMatrix_bilinear C Z h hz
  have hcomm : Commute B Z := by
    have hs := (binMatrix_abs_summable Z h).of_norm.hasSum
    let s : Set (Mat (I:=I)) := {B | Commute B Z}
    have hc : IsClosed s := isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    apply hc.mem_of_tendsto hs
    apply Filter.Eventually.of_forall
    intro t
    change (∑ k ∈ t, (signCoeff k:ℂ) • Z^k)*Z=Z*(∑ k ∈ t, (signCoeff k:ℂ) • Z^k)
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_mul_assoc,mul_smul_comm,←pow_succ,pow_succ']
  have hd : (1-Z)*B=B*(1-Z) := by rw [sub_mul,mul_sub,one_mul,mul_one,hcomm.eq]
  change Bᵀ*(C*(1-Z))*B=C
  calc
    _ = C*B*((1-Z)*B) := by rw [←mul_assoc Bᵀ C,hb,mul_assoc]
    _ = C*(B*B*(1-Z)) := by rw [hd]; simp only [mul_assoc]
    _ = C := by dsimp [B]; rw [binMatrix_square_mul Z h,mul_one]

open ActualU2PfaffianCongruence
/-- A genuine local congruence consequence of the literal ordered Pfaffian:
any bilinear-relative norm ball centered at the identity preserves its nonzero
coefficient. No Pfaffian-square theorem is assumed. -/
theorem actual_pledged_pf_nonzero (r:ℕ) [Nonempty (Fin (r*2))]
    (C Z:Matrix (Fin (r*2)) (Fin (r*2)) ℂ) (h:‖Z‖<1) (hz:Zᵀ*C=C*Z)
    (hc:pfaffianOrdered (r*2) C≠0) : pfaffianOrdered (r*2) (C*(1-Z))≠0 := by
  intro hp
  have hh := actual_ordered_pf_congr r (C*(1-Z)) (binMatrix Z)
  rw [binMatrix_congr_to_C C Z h hz,hp,mul_zero] at hh
  exact hc hh

#print axioms binMatrix_abs_summable
#print axioms binMatrix_square_mul
#print axioms binMatrix_bilinear
#print axioms binMatrix_congr_to_C
#print axioms actual_pledged_pf_nonzero
end
end XuGap.ActualU2PfaffianBinomial
