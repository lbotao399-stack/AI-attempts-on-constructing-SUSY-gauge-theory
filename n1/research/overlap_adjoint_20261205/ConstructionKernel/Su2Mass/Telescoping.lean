import Su2Construction.Thermodynamic

/-! All source rows stay in their original order. Only the quadratic entries vary with the temporary mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem factor_unit {A : Fin d → ℂ} (ha : ∀ i, ‖A i‖ ≤ 1) :
    ‖∏ i, A i‖ ≤ 1 :=
  (Finset.norm_prod_le _ _).trans (Finset.prod_le_one
    (fun _ _ => norm_nonneg _) (fun i _ => ha i))

theorem factor_difference {A B : Fin d → ℂ} (ha : ∀ i, ‖A i‖ ≤ 1) (hb : ∀ i, ‖B i‖ ≤ 1)
    (he : ∀ i, ‖A i - B i‖ ≤ t) :
    ‖(∏ i, A i) - ∏ i, B i‖ ≤ d*t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hx := ih (A:=fun i => A i.succ) (B:=fun i => B i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => he i.succ)
    let X := ∏ i : Fin d, A i.succ
    let Y := ∏ i : Fin d, B i.succ
    have hy : ‖Y‖ ≤ 1 := factor_unit (fun i => hb i.succ)
    rw [Fin.prod_univ_succ A,Fin.prod_univ_succ B,Nat.cast_succ,add_mul,one_mul]
    change ‖A 0 * X - B 0 * Y‖ ≤ _
    rw [show A 0 * X - B 0 * Y = A 0 * (X - Y) + (A 0 - B 0) * Y by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (ha 0)).trans hx)
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (he 0))

theorem permutation_unit (π : Equiv.Perm (Fin n)) : ‖((Equiv.Perm.sign π : ℤ):ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> simp [h]

theorem taylor_denominator (d : ℕ) : 1 ≤ ‖(2:ℂ)^d * (d.factorial:ℂ)‖ := by
  rw [norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_natCast]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by
    exact_mod_cast Nat.factorial_pos d)

theorem permutation_sum (f : Equiv.Perm (Fin n) → ℂ) (d : ℕ)
    (hf : ∀ π, ‖f π‖ ≤ t) :
    ‖(∑ π, f π) / ((2:ℂ)^d * (d.factorial:ℂ))‖ ≤ (n.factorial:ℝ) * t := by
  rw [norm_div]
  apply (div_le_self (norm_nonneg _) (taylor_denominator d)).trans
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    using norm_sum_le_of_le (f:=f) (n:=fun _ => t) Finset.univ (fun π _ => hf π)

end XuGap.Su2Construction
end
