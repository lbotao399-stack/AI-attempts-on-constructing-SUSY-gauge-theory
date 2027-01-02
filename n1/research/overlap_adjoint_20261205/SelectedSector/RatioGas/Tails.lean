import RatioGas.Selection

/-! Volume-independent selection tails, including arbitrary signed-integral moduli under a simultaneous pointwise product bound. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
  (S : Finset (Site m)) (z : Site m) (r : ℕ) {v : Finset I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {α R : ℝ} (ha : 0 ≤ α)
variable (hR : 0 < R) (b : budget A r p α R) (small : volume r*R ≤ 1)

variable (f : Finset I → ℝ) {C : ℝ} (hf : ∀ v, 0 ≤ f v)
  (maj : ∀ v, f v ≤ C * ∏ i ∈ v, p i) (hc : 0 ≤ C)

include hp ha hR small b hf maj hc in
theorem anchor_bound (d : ℕ) :
    Summable (anchored A S r f α d) ∧
      (∑' v, anchored A S r f α d v) ≤
        C * Real.exp (α * coverNumber r S) * (volume r*R)^d *
          Real.exp ((volume r)⁻¹*S.card) := by
  have hv := positive r
  have nn := tilt_nn A r p hp (α:=α) hR
  have u := complete A S _ nn (inv_nonneg.mpr hv.le) (reserve A r p hp hR b)
    (by rw [add_comm]; exact Real.add_one_le_exp _)
  refine collect (fun v => ?_) (by positivity) (fun v => ?_) u
  · unfold anchored
    split
    · exact mul_nonneg (hf _) (Real.exp_nonneg _)
    exact le_rfl
  unfold anchored
  split
  next e =>
    rw [bill,if_pos e.1]
    exact pay A r p hp ha hR small f maj hc e.2 (cover A S r e.1)
  exact mul_nonneg (by positivity) (nonneg A S _ nn _)

include hp ha hR small b hf maj hc in
theorem point_bound (d : ℕ) :
    Summable (pointed A z r f α d) ∧
      (∑' v, pointed A z r f α d v) ≤ C * R * (volume r*R)^d := by
  have hv := positive r
  have nn := tilt_nn A r p hp (α:=α) hR
  have u := nonempty A z _ nn (inv_nonneg.mpr hv.le) (reserve A r p hp hR b)
    (by rw [add_comm]; exact Real.add_one_le_exp _)
  have e : C*R*(volume r*R)^d = C*(volume r*R)^(d+1)*(volume r)⁻¹ := by
    rw [pow_succ]
    field_simp
  rw [e]
  refine collect (fun v => ?_) (by positivity) (fun v => ?_) u
  · unfold pointed
    split
    · exact mul_nonneg (hf _) (Real.exp_nonneg _)
    exact le_rfl
  unfold pointed
  split
  next e =>
    have n := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) e.2)
    rw [rooted,if_pos n,bill,if_pos e.1]
    simpa using pay A r p hp ha hR small f maj hc e.2
      ((root_cover A z r n e.1).trans_eq (Nat.zero_add _).symm)
  exact mul_nonneg (by positivity) (root_nn A z _ nn _)

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.anchor_bound
#print axioms XuGap.RatioGas.point_bound
