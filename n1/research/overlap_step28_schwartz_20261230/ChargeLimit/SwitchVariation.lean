import ChargeLimit.Switch
import ChargeLimit.Insertions

/-! The coefficient in the nonzero single variation has two Dirac
matrices. It has no free vector index. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames

lemma pair_identity (A : Spin) (ρ σ : Fin 4) :
    (∑ i, ∑ j, (row A⁻¹ ρ i * row A⁻¹ σ j) • (diracGamma i * diracGamma j)) *
        spinor A = spinor A * (diracGamma ρ * diracGamma σ) := by
  rw [← Matrix.mul_assoc (spinor A),equivariance,Matrix.mul_assoc _ (spinor A),
    equivariance,← Matrix.mul_assoc _ _ (spinor A)]
  congr 1
  simp only [combo,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

def pairCoefficient (α : Fin 4) : Paper.Field → ℂ
  | .bilinear _ => 0
  | .strength i j k => (diracGamma i * diracGamma j) α k

lemma pair_covariance {A : Spin} {α β : Fin 4} (h : Select A α β) (m : Paper.Field) :
    ∑ l, pairCoefficient α l * covariance A⁻¹ l m = pairCoefficient β m := by
  rw [sum_fields]
  cases m with
  | bilinear b => simp [pairCoefficient,covariance]
  | strength ρ σ d =>
    have hm := pair_identity A ρ σ
    simp only [Matrix.sum_mul,Matrix.smul_mul] at hm
    have he := congrArg (fun M : Four => M α d) hm
    have hk (M : Four) : (M * spinor A) α d = ∑ k, M α k * spinor A k d := Matrix.mul_apply
    have hj (M : Four) : (spinor A * M) α d = ∑ k, spinor A α k * M k d := Matrix.mul_apply
    unfold Select at h
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      hk,hj,h,ite_mul,one_mul,
      zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,row,Finset.mul_sum] at he
    simp only [pairCoefficient,covariance,zero_mul,Finset.sum_const_zero,zero_add,inv_inv]
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring

variable {T : QuantumTheory}

lemma varied_expansion (T : QuantumTheory) (w : ℂ) (α : Fin 2) (f : Test) :
    varied T w α true f =
      w • ∑ l, pairCoefficient (Fin.castAdd 2 α) l • T.field l f := by
  rw [sum_fields]
  simp only [pairCoefficient,zero_smul,Finset.sum_const_zero,zero_add]
  rfl

theorem pull_varied (V : Kinematics T) {A : Spin} {α β : Fin 2}
    (h : Select A (Fin.castAdd 2 α) (Fin.castAdd 2 β)) (w : ℂ) (b : Bool) (f : Test) :
    pull V 0 A (varied T w α b f) = varied T w β b (tilt 0 A f) := by
  cases b
  · simp [varied,pull]
  have he (l : Paper.Field) : undo V 0 A * T.field l f * act V 0 A =
      ∑ m, covariance A⁻¹ l m • T.field m (tilt 0 A f) := pull_field V 0 A l f
  rw [varied_expansion,varied_expansion]
  simp only [pull,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,he]
  congr 1
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,pair_covariance h]

lemma pull_scalar (V : Kinematics T) (A : Spin) (b : Bool) (f : Test) :
    pull V 0 A (T.field (.bilinear b) f) = T.field (.bilinear b) (tilt 0 A f) := by
  rw [pull_field,sum_fields]
  simp [covariance,ite_smul]

end ChargeLimit.Physical.Frames
