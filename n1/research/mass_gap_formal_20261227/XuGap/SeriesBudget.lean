import XuGap.FiniteStart

/-!
# A convolution estimate without interchanging infinite sums

v j k is the part of the j-th normalized column still below the
k-th mass threshold. The bound on u concerns only the portions
at comparable mass and energy. Sum the finite outer block first,
then telescope in k at fixed block size.
-/
noncomputable section
open Real Filter Topology
namespace XuGap

theorem sum_barrier {a : ℕ → ℝ} {r B C : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1)
    (hb : 0 ≤ B) (hs : ∀ k, a k ≤ B*r^k + a (k+1)) (ht : ∀ k, a k ≤ C*r^k) :
    a 0 ≤ B/(1-r) := by
  let M := B/(1-r)
  have hm : 0 ≤ M := div_nonneg hb (sub_nonneg.mpr h₁.le)
  have e : M*(1-r)=B := div_mul_cancel₀ _ (sub_pos.mpr h₁).ne'
  have step (k : ℕ) : a 0 + M*r^k ≤ M + a k := by
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
      rw [pow_succ]
      linarith only [ih,hs k,congrArg (fun x => x*r^k) e]
  have bound (k : ℕ) : a 0 ≤ M+C*r^k := by
    have hz : 0 ≤ M*r^k := mul_nonneg hm (pow_nonneg h₀ _)
    linarith only [step k,ht k,hz]
  have hl : Tendsto (fun k : ℕ => M+C*r^k) atTop (𝓝 M) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul C |>.const_add M
  exact ge_of_tendsto hl (Eventually.of_forall bound)

theorem shifted_budget {v : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {r A B C : ℝ}
    (h₀ : 0 ≤ r) (h₁ : r < 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (split : ∀ j k, v j k ≤ A*r^k*u (j+k) + v j (k+1))
    (tail : ∀ j k, v j k ≤ C*r^k)
    (cap : ∀ J N : ℕ, (∑ i ∈ Finset.range N, u (J+i)) ≤ B)
    (J N : ℕ) :
    (∑ i ∈ Finset.range N, v (J+i) 0) ≤ A*B/(1-r) := by
  refine sum_barrier (a := fun k => ∑ i ∈ Finset.range N, v (J+i) k)
    (C := (N:ℝ)*C) h₀ h₁ (mul_nonneg ha hb) ?_ ?_
  · intro k
    refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ => split (J+i) k)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    refine add_le_add ?_ le_rfl
    simp_rw [show ∀ i : ℕ, J+i+k=J+k+i by intros; omega]
    exact (mul_le_mul_of_nonneg_left (cap (J+k) N)
      (mul_nonneg ha (pow_nonneg h₀ _))).trans_eq (by ring)
  intro k
  refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ => tail (J+i) k)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]

theorem shifted_weight {v : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {r w A B : ℝ}
    (h₀ : 0 ≤ r) (hw : 1 ≤ w) (h₁ : w*r < 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (split : ∀ j k, v j k ≤ A*r^k*u (j+k) + v j (k+1))
    (cap : ∀ J N : ℕ, (∑ i ∈ Finset.range N, u (J+i)) ≤ B)
    (J N M : ℕ) :
    (∑ i ∈ Finset.range N, ∑ k ∈ Finset.range M,
      w^k * (v (J+i) k - v (J+i) (k+1))) ≤ A*B/(1-w*r) := by
  have hw' := zero_le_one.trans hw
  have sm (j k : ℕ) : w^k * (v j k - v j (k+1)) ≤
      A*(w*r)^k*u (j+k) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (split j k))
      (pow_nonneg hw' k)).trans_eq (by ring)
  let a (k : ℕ) := ∑ i ∈ Finset.range N, w^k*(v (J+i) k - v (J+i) (k+1))
  have h (k : ℕ) : a k ≤ A*B*(w*r)^k := by
    refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ => sm (J+i) k)).trans ?_
    rw [← Finset.mul_sum]
    simp_rw [show ∀ i : ℕ, J+i+k=J+k+i by intros; omega]
    exact (mul_le_mul_of_nonneg_left (cap (J+k) N) (by positivity)).trans_eq (by ring)
  rw [Finset.sum_comm]
  let D := A*B/(1-w*r)
  have hd : 0 ≤ D := div_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h₁.le)
  have e : D*(1-w*r) = A*B := div_mul_cancel₀ _ (sub_pos.mpr h₁).ne'
  have hM (m : ℕ) : (∑ k ∈ Finset.range m, a k)+D*(w*r)^m ≤ D := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ]
      linarith only [ih,h m,congrArg (fun x => x*(w*r)^m) e]
  exact (le_add_of_nonneg_right (mul_nonneg hd (pow_nonneg (mul_nonneg hw' h₀) M))).trans (hM M)

#print axioms XuGap.sum_barrier
#print axioms XuGap.shifted_budget
#print axioms XuGap.shifted_weight
end XuGap
