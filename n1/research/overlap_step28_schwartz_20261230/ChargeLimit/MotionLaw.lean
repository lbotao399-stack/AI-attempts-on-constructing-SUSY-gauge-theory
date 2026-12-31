import ChargeLimit.CurrentCovariance

/-! Composition of the tensor-spinor field matrices, including the order
of the two factors in the inverse spinor action. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames

lemma L_mul (A B : Spin) (x : X) : L (A*B) x = L A (L B x) := by
  apply WithLp.ofLp_injective
  apply hat_injective
  simp only [L_apply,test_lorentz,show (A*B).val = A.val * B.val from rfl,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma lorentz_mul (A B : Spin) : lorentz (A*B) = lorentz A * lorentz B := by
  ext i j
  have h := congrArg (fun x : X => x i) (L_mul A B (EuclideanSpace.single j 1))
  rw [L_col] at h
  change _ = (lorentz A *ᵥ (L B (EuclideanSpace.single j 1)).ofLp) i at h
  simpa [Matrix.mulVec,dotProduct,L_col,Matrix.mul_apply] using h

lemma spinor_mul (A B : Spin) : spinor (A*B) = spinor A * spinor B := by
  change blocks (A*B).val 0 0 ((A*B)⁻¹).valᴴ =
    blocks A.val 0 0 (A⁻¹).valᴴ * blocks B.val 0 0 (B⁻¹).valᴴ
  rw [blocks_mul,_root_.mul_inv_rev,show (B⁻¹ * A⁻¹).val = (B⁻¹).val * (A⁻¹).val from rfl,
    Matrix.conjTranspose_mul]
  simp

private lemma reverse_sum (f : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ j, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma covariance_mul (A B : Spin) (l j : Paper.Field) :
    covariance (A*B) l j = ∑ r, covariance B l r * covariance A r j := by
  rw [sum_fields]
  cases l <;> cases j
  · simp [covariance]
  · simp [covariance]
  · simp [covariance]
  · simp only [covariance,zero_mul,Finset.sum_const_zero,zero_add,lorentz_mul,_root_.mul_inv_rev,
      spinor_mul,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
      Finset.sum_mul]
    rw [reverse_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring

open CoreDomain

lemma event_onto (a : X) (A : Spin) : Function.Surjective (event a A) :=
  fun y => ⟨_,flip a A y⟩

lemma push_unique (a : X) (A : Spin) {f g : Test} (h : ∀ x, g (event a A x) = f x) :
    g = push a A f := by
  apply SchwartzMap.ext
  intro y
  obtain ⟨x,rfl⟩ := event_onto a A y
  exact (h x).trans (push_eval a A f x).symm

lemma push_one (f : Test) : push 0 1 f = f := by
  apply Eq.symm
  apply push_unique
  intro x
  change f (0 + WithLp.toLp 2 (lorentz 1 *ᵥ x.ofLp)) = _
  rw [lorentz_one,Matrix.one_mulVec,WithLp.toLp_ofLp,zero_add]

lemma push_mul (a b : X) (A B : Spin) (f : Test) :
    push (event a A b) (A*B) f = push a A (push b B f) := by
  apply Eq.symm
  apply push_unique
  intro x
  have he : event (event a A b) (A*B) x = event a A (event b B x) := by
    simp only [event,L_mul,map_add,add_assoc]
  rw [he]
  exact (push_eval a A (push b B f) (event b B x)).trans (push_eval b B f x)

end ChargeLimit.Physical.Frames
