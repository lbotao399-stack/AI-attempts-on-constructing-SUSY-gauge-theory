import XuGap.NativeFourier947
namespace XuGap.NativeFourierParseval947
noncomputable section
open scoped BigOperators InnerProductSpace
open Finset XuGap.NativeFourier947
variable {N:ℕ} [NeZero N] {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def transform (v:Site (N:=N)→E) (k:Site (N:=N)) : E :=
  ∑ x:Site (N:=N),star (character k x) • v x

theorem transform_inner (v u:Site (N:=N)→E) (k:Site (N:=N)) :
    ⟪transform v k,transform u k⟫_ℂ=
      ∑ x:Site (N:=N),∑ y:Site (N:=N),
        (character k x*star (character k y))*⟪v x,u y⟫_ℂ := by
  unfold transform
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro x hx
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [inner_smul_left,inner_smul_right,starRingEnd_apply,star_star]
  ring

/-- True finite Parseval on the entire four-dimensional periodic
native chart and arbitrary Hilbert-valued spin-color rows. The counting
measure factor is N^4, not a chosen approximate norm. -/
theorem transform_parseval_inner (v u:Site (N:=N)→E) :
    (∑ k:Site (N:=N),⟪transform v k,transform u k⟫_ℂ)=
      (N:ℂ)^4 * ∑ x:Site (N:=N),⟪v x,u x⟫_ℂ := by
  classical
  simp_rw [transform_inner]
  calc
    _ = ∑ x:Site (N:=N),∑ y:Site (N:=N),∑ k:Site (N:=N),
        (character k x*star (character k y))*⟪v x,u y⟫_ℂ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.sum_comm
    _ = ∑ x:Site (N:=N),∑ y:Site (N:=N),
        (if x=y then (N:ℂ)^4 else 0)*⟪v x,u y⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [←Finset.sum_mul]
      have hh : (∑ k:Site (N:=N),character k x*star (character k y)) =
          if x=y then (N:ℂ)^4 else 0 := by
        simp_rw [character_symm _ x,character_symm _ y,mul_comm (character x _)]
        rw [character_orthogonal]
        by_cases h:x=y <;> simp [h,eq_comm]
      rw [hh]
    _ = _ := by simp [ite_mul,Finset.mul_sum]

theorem transform_parseval (v:Site (N:=N)→E) :
    (∑ k:Site (N:=N),‖transform v k‖^2)=(N:ℝ)^4 * ∑ x:Site (N:=N),‖v x‖^2 := by
  have h:=transform_parseval_inner v v
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h
end
end XuGap.NativeFourierParseval947
#print axioms XuGap.NativeFourierParseval947.transform_inner
#print axioms XuGap.NativeFourierParseval947.transform_parseval_inner
#print axioms XuGap.NativeFourierParseval947.transform_parseval
