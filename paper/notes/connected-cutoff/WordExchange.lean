import GaussianExchange

/-! # Exchange estimate for arbitrarily long Grassmann words -/
namespace Paper.Occupied
open Matrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem word_derivative_bound (f : Grass n →ₗ[ℂ] ℂ) (g : n → ℂ) (w : List n) {B : ℝ}
    (h : ∀ a p b, w = a ++ p :: b → ‖f (word (a++b))‖ * ‖g p‖ ≤ B) :
    ‖∑ p, f (deriv p (word w)) * g p‖ ≤ w.length * B := by
  induction w using List.reverseRecOn generalizing f with
  | nil => simp [word,deriv_one]
  | append_singleton w q ih =>
    let F := f.comp (LinearMap.mulRight ℂ (gen q))
    have hs : ‖∑ p, F (deriv p (word w)) * g p‖ ≤ w.length * B := by
      apply ih
      intro a p b he
      have hh := h a p (b++[q]) (by simp [he])
      rw [← List.append_assoc,word_append,word_single] at hh
      exact hh
    have ht := h w q [] rfl
    rw [List.append_nil] at ht
    simp only [word_append,word_single,deriv_gen,map_sub,apply_ite f,map_zero,sub_mul,
      ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,add_comm (w.length * B)]
    exact add_le_add ht hs

theorem exchange_last_bound (f : Grass n →ₗ[ℂ] ℂ)
    (hf : ∀ x y, (∑ p, f (deriv p x) * f (y * gen p)) +
      (∑ p, f (x * gen p) * f (deriv p y)) = 0)
    (w z : List n) (i j : n) {B : ℝ}
    (ha : ∀ a p b, w = a ++ p :: b →
      ‖f (word (a++b))‖ * ‖f (word z * gen i * gen j * gen p)‖ ≤ B)
    (hb : ∀ a p b, z = a ++ p :: b →
      ‖f (word (a++b) * gen i * gen j)‖ * ‖f (word w * gen p)‖ ≤ B) :
    ‖f (word w * gen i) * f (word z * gen j) - f (word w * gen j) * f (word z * gen i)‖ ≤
      w.length * B + z.length * B := by
  have h := hf (word w) (word z * gen i * gen j)
  simp only [deriv_gen,sub_mul,ite_mul,zero_mul,map_sub,apply_ite f,map_zero,mul_sub,
    mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  let F := (f.comp (LinearMap.mulRight ℂ (gen j))).comp (LinearMap.mulRight ℂ (gen i))
  have h1 := word_derivative_bound f (fun p => f (word z * gen i * gen j * gen p)) w ha
  have h2 := word_derivative_bound F (fun p => f (word w * gen p)) z hb
  have h3 : f (word w * gen i) * f (word z * gen j) -
      f (word w * gen j) * f (word z * gen i) =
      (∑ p, f (deriv p (word w)) * f (word z * gen i * gen j * gen p)) +
      (∑ p, F (deriv p (word z)) * f (word w * gen p)) := by
    simp only [F,LinearMap.comp_apply,LinearMap.mulRight_apply]
    simp_rw [mul_comm (f (deriv _ (word z) * gen i * gen j))]
    linear_combination -h
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end
end Paper.Occupied
