import Paper.Bilinear

/-! # The local bilinear contraction in a product of insertions

The preceding factor can have arbitrary Grassmann degree. Only its right
derivatives in the first copy at the insertion site have to vanish. -/
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Matrix
noncomputable section

section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {C B : Matrix n n ℂ} (a : Cᵀ = -C) (s : C*C = -1)
include a s

private lemma contract_right_pair (Y : Grass (n ⊕ n)) (p : n ⊕ n) (q : n)
    (hq : ∀ r, C q r ≠ 0 → deriv (Sum.inl r) Y = 0) :
    berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * (Y * (gen p * gen (Sum.inl q)))) =
      ∑ r, C q r * berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) *
        (if Sum.inl r = p then Y else 0)) := by
  rw [← mul_assoc Y,gaussian_parts a s]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : C q r = 0
  · rw [h,zero_mul,zero_mul]
  · rw [deriv_gen,hq r h,zero_mul,sub_zero]

theorem pair_average_left (Y : Grass (n ⊕ n)) (p q : n)
    (hp : ∀ r, C p r ≠ 0 → deriv (Sum.inl r) Y = 0)
    (hq : ∀ r, C q r ≠ 0 → deriv (Sum.inl r) Y = 0) :
    berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) *
      (Y * ((gen (Sum.inl p) + gen (Sum.inr p)) * (gen (Sum.inl q) + gen (Sum.inr q))))) =
    berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) *
      (Y * (gen (Sum.inr p) * gen (Sum.inr q)))) +
    C q p * berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * Y) := by
  have k1 := contract_right_pair (B:=B) a s Y (Sum.inl p) q hq
  have k2 := contract_right_pair (B:=B) a s Y (Sum.inr p) q hq
  have k3 := contract_right_pair (B:=B) a s Y (Sum.inr q) p hp
  simp only [Sum.inl.injEq,reduceCtorEq,if_false,mul_zero,map_zero,Finset.sum_const_zero,
    mul_ite,Finset.sum_ite_eq',Finset.mem_univ,if_true,apply_ite berezinOn] at k1 k2 k3
  have k4 : berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) *
      (Y * (gen (Sum.inl p) * gen (Sum.inr q)))) = 0 := by
    rw [gen_swap,mul_neg,mul_neg,map_neg,k3,neg_zero]
  simp only [add_mul,mul_add,map_add,k1,k2,k4,add_zero,zero_add]
  exact add_comm _ _

end

variable {N : ℕ+}

lemma shear_gluino (p : Component N) :
    subst shear (subst first (gluino p)) = gen (Sum.inl p) + gen (Sum.inr p) := by
  change subst shear (subst first (gen p)) = _
  rw [subst_comp,subst_gen]
  simp [shear,first,fromCols_mul_fromBlocks,Matrix.one_apply]

lemma second_gluino (p : Component N) : subst second (gluino p) = gen (Sum.inr p) := by
  change subst second (gen p) = _
  rw [subst_gen]
  simp [second,Matrix.one_apply]

lemma charge_row_deriv (x : Lattice N) (Y : Grass (Component N ⊕ Component N))
    (hY : ∀ α a, deriv (Sum.inl (x,α,a)) Y = 0) (α : Fin 4) (a : Fin 3)
    (r : Component N) (hr : onSpin chargeConj (x,α,a) r ≠ 0) :
    deriv (Sum.inl r) Y = 0 := by
  obtain ⟨y,γ,d⟩ := r
  by_cases h : x = y
  · subst y
    exact hY γ d
  · exact (hr (by simp [onSpin,h])).elim

lemma shear_pair_component (B : FieldOp N) (x : Lattice N)
    (Y : Grass (Component N ⊕ Component N))
    (hY : ∀ α a, deriv (Sum.inl (x,α,a)) Y = 0) (α β : Fin 4) (a : Fin 3) :
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (Y * subst shear (subst first (gluino (x,α,a) * gluino (x,β,a))))) =
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (Y * subst second (gluino (x,α,a) * gluino (x,β,a)))) +
    chargeConj β α * berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) * Y) := by
  rw [map_mul (subst first),map_mul (subst shear),shear_gluino,shear_gluino,
    map_mul (subst second),second_gluino,second_gluino,
    pair_average_left charge_transpose field_square Y (x,α,a) (x,β,a)
      (charge_row_deriv x Y hY α a) (charge_row_deriv x Y hY β a)]
  simp [onSpin]

/-- The only contraction of the auxiliary pair contributes minus six
times the integral of the preceding factor. -/
theorem shear_pair (B : FieldOp N) (x : Lattice N) (u : Bool) (V : GaugeField (N*2))
    (Y : Grass (Component N ⊕ Component N))
    (hY : ∀ α a, deriv (Sum.inl (x,α,a)) Y = 0) :
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (Y * subst shear (subst first (plainBilinear x u)))) =
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (Y * subst second (latticeField x V (.bilinear u)))) := by
  have h6 : (6 • (1 : Grassmann N)) = (6 : ℂ) • (1 : Grassmann N) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  have w := six u
  unfold plainBilinear latticeField
  dsimp only
  rw [h6]
  generalize chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive)) = X at w ⊢
  simp only [map_sum,map_sub,map_smul,map_one,mul_sub,mul_one,Finset.mul_sum,mul_smul_comm,
    shear_pair_component B x Y hY,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  rw [sub_eq_add_neg]
  congr 1
  have hw := congrArg (fun z : ℂ => z *
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) * Y)) w
  simp only [Finset.sum_mul,mul_assoc,neg_mul] at hw
  exact hw

end
end Paper.Occupied
