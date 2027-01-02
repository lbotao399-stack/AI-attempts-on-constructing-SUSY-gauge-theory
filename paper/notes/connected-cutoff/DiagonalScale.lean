import DiagonalEven

/-! # Scaling the Wilson column by the growth rate of its bilinear subsets

Each strength contributes one power and each bilinear two powers
of the inverse auxiliary weight. The parameter q can be chosen at
each order, without changing the coupling or the Wilson law.
-/
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section
variable {N : ℕ+} {j : ℕ} (l : Fin j → Field) (Z : Matrix Field Field ℂ)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0)

theorem pairedFactor_scale (d : ℝ) (m : Field) :
    pairedFactor d m = pairedFactor 1 m * d⁻¹ ^ (2 - pairedDegree m) := by
  cases m <;> simp [pairedFactor,pairedDegree,div_eq_mul_inv]

include hZ
theorem pairedRows_scale (d : ℝ) :
    (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) =
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor 1 m) *
        d⁻¹ ^ (2*j - ∑ i, pairedDegree (l i)) := by
  have hp : 2*j - ∑ i, pairedDegree (l i) = ∑ i, (2 - pairedDegree (l i)) := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => show pairedDegree (l i) ≤ 2 from by
      cases l i <;> simp [pairedDegree])]
    simp [mul_comm]
  rw [hp,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (l i).fermionic ↔ m.fermionic
  · rw [pairedFactor_scale d m,pairedDegree_fermionic h,mul_assoc]
  · simp [hZ _ _ h]

variable (x : Fin j → Lattice N) (hx : Function.Injective x)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) {s C : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ bilinearSublists x, ‖expectation β w (diagonalProduct u)‖ ≤ C * (s^2)^u.length)
include hx hw hs h

theorem local_column_wilson_parameter {q : ℝ} (hq : 0 < q) :
    let k := ∑ i, pairedDegree (l i)
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor 1 m) * Real.sqrt k.factorial) *
        (C * (1+q^2)^j) * (s/q)^(2*j-k) := by
  intro k
  have hd := div_pos hq hs
  have hn : 0 ≤ (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor (q/s) m) * Real.sqrt k.factorial :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (pairedFactor_nonneg hd _)) (Real.sqrt_nonneg _)
  refine (local_column_wilson_parity x β hw hd hx l Z hZ).trans
    ((mul_le_mul_of_nonneg_left (diagonalSum_growth x hx (q/s) _ h) hn).trans_eq ?_)
  rw [pairedRows_scale l Z hZ,inv_div,div_pow q s,div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]
  unfold k
  ring

theorem local_column_wilson_scaled :
    let k := ∑ i, pairedDegree (l i)
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor 1 m) * Real.sqrt k.factorial) *
        (C * 2^j) * s^(2*j-k) := by
  simpa only [one_pow,one_add_one_eq_two,div_one] using
    local_column_wilson_parameter l Z hZ x hx β hw hs h (show (0:ℝ) < 1 by norm_num)

end
end Paper.Occupied
