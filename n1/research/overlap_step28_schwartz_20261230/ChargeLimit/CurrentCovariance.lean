import ChargeLimit.Gamma
import ChargeLimit.TimeWall

/-! Poincaré transport of the finite-radius current. The scalar
test is pulled back by the inverse group element in the field law. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames

def labels : (Bool ⊕ (Fin 4 × Fin 4 × Fin 4)) ≃ Paper.Field where
  toFun
    | .inl b => .bilinear b
    | .inr (i,j,k) => .strength i j k
  invFun
    | .bilinear b => .inl b
    | .strength i j k => .inr (i,j,k)
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

lemma sum_fields {M : Type*} [AddCommMonoid M] (f : Paper.Field → M) :
    ∑ l, f l = (∑ b, f (.bilinear b)) + ∑ i, ∑ j, ∑ k, f (.strength i j k) := by
  rw [← Equiv.sum_comp labels f,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

def coefficient (z y : ℂ) (μ α : Fin 4) : Paper.Field → ℂ
  | .bilinear _ => 0
  | .strength i j k => kernel z y μ i j α k

theorem coefficient_covariance (A : Spin) (z y : ℂ) (ν α : Fin 4) (m : Paper.Field) :
    ∑ l, coefficient z y ν α l * covariance A⁻¹ l m =
      ∑ γ, spinor A α γ * ∑ μ, row A ν μ * coefficient z y μ γ m := by
  rw [sum_fields]
  cases m with
  | bilinear b => simp [coefficient,covariance]
  | strength ρ σ d =>
    have hm := kernel_identity A z y ν ρ σ
    simp only [Matrix.sum_mul,Matrix.smul_mul] at hm
    have he := congrArg (fun M : Four => M α d) hm
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Finset.mul_sum,row] at he
    simp only [coefficient,covariance,zero_mul,Finset.sum_const_zero,zero_add,inv_inv,
      row,Finset.mul_sum]
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring

lemma coefficient_weyl (A : Spin) (z y : ℂ) (α : Fin 2) (m : Paper.Field) :
    ∑ β : Fin 2, (A⁻¹).val α β *
      (∑ l, coefficient z y 3 (Fin.castAdd 2 β) l * covariance A⁻¹ l m) =
      ∑ μ, row A 3 μ * coefficient z y μ (Fin.castAdd 2 α) m := by
  simp_rw [coefficient_covariance]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (Fin.castAdd 2 α)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [← mul_assoc,← Finset.sum_mul,upper,if_true,one_mul]
  · intro γ _ hγ
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun μ _ => by
      simp only [← mul_assoc,← Finset.sum_mul,upper,if_neg (Ne.symm hγ),zero_mul]
  · simp

variable {T : QuantumTheory} {z y : ℂ}

lemma expand (T : QuantumTheory) (z y : ℂ) (μ α : Fin 4) (f : Test) :
    T.supercurrent z y μ α f =
      ∑ l, coefficient z y μ α l • T.field l f := by
  rw [sum_fields]
  simp only [coefficient,zero_smul,Finset.sum_const_zero,zero_add]
  rfl

lemma pull_field (W : Kinematics T) (a : X) (A : Spin) (l : Paper.Field) (f : Test) :
    pull W a A (T.field l f) =
      ∑ m, covariance A⁻¹ l m • T.field m (tilt a A f) := by
  apply LinearMap.ext
  intro v
  change undo W a A (T.field l f (act W a A v)) = _
  have he := CoreDomain.covariance_D W (back a A) A⁻¹ l f (act W a A v)
  have eu : act W (back a A) A⁻¹ (act W a A v) = v := undo_act W a A v
  simpa only [eu,undo,tilt,LinearMap.sum_apply,LinearMap.smul_apply] using he

lemma pull_current (W : Kinematics T) (z y : ℂ) (a : X) (A : Spin)
    (ν α : Fin 4) (f : Test) :
    pull W a A (T.supercurrent z y ν α f) = ∑ m,
      (∑ l, coefficient z y ν α l * covariance A⁻¹ l m) • T.field m (tilt a A f) := by
  rw [expand]
  have he (l : Paper.Field) : undo W a A * T.field l f * act W a A =
      ∑ m, covariance A⁻¹ l m • T.field m (tilt a A f) := pull_field W a A l f
  simp only [pull,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,he,
    Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem transport_test (W : Kinematics T) (z y : ℂ) (a : X) (A : Spin)
    (α : Fin 2) (f : Test) :
    ∑ β : Fin 2, (A⁻¹).val α β • pull W a A (T.supercurrent z y 3 (Fin.castAdd 2 β) f) =
      ∑ μ, row A 3 μ • T.supercurrent z y μ (Fin.castAdd 2 α) (tilt a A f) := by
  simp only [pull_current,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,coefficient_weyl]
  simp only [expand,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem transported_eq (W : Kinematics T) (c : conserved T z y) (a : X) (A : Spin)
    (α : Fin 2) (n : ℕ) :
    transported W c a A α n =
      ∑ μ, row A 3 μ • T.supercurrent z y μ (Fin.castAdd 2 α) (tilt a A (standard n)) := by
  exact transport_test W z y a A α (standard n)

end ChargeLimit.Physical.Frames
