import XuGap.Sprint170Localization

/-! A supplier of the quadratic localization premise. The test arrays
store the profile slots in label order. Stop at the first remainder, with
at most four derivatives of either profile. -/
noncomputable section
namespace XuGap.Sprint170
open Finset XuGap.Sprint22

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup F]

def triangle (W : X →+ Y →+ F) (p : ℕ → X) (q : ℕ → Y) : F :=
  ∑ i ∈ range 4, ∑ j ∈ range (4-i), W (p i) (q j)

theorem stopped (W : X →+ Y →+ F) (x : X) (y : Y) (p : ℕ → X) (q : ℕ → Y) :
    W x y - triangle W p q =
      W (x - ∑ i ∈ range 4, p i) y +
        ∑ i ∈ range 4, W (p i) (y - ∑ j ∈ range (4-i), q j) := by
  have he : (∑ i ∈ range 4, W (p i)) y = ∑ i ∈ range 4, W (p i) y := by
    simp only [sum_range_succ, range_zero, sum_empty, AddMonoidHom.add_apply,
      AddMonoidHom.zero_apply]
  simp only [triangle, map_sub, map_sum, AddMonoidHom.sub_apply, he,
    sum_sub_distrib]
  abel

/-- c is the unweighted cover cost. K bounds the profile constants
and δ pays one order of the diameter and Lipschitz length. -/
def Tested (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (u : F) (c K δ : ℝ) : Prop :=
  ∃ (W : X →+ Y →+ F) (x : X) (y : Y),
    (∀ a b, ‖W a b‖ ≤ c * ‖a‖ * ‖b‖) ∧ ‖y‖ ≤ K ∧
    ((∃ (p : ℕ → X) (q : ℕ → Y),
        (∀ i < 4, ‖p i‖ ≤ K * δ^i) ∧
        ‖x - ∑ i ∈ range 4, p i‖ ≤ K * δ^4 ∧
        (∀ i < 4, ‖y - ∑ j ∈ range (4-i), q j‖ ≤ K * δ^(4-i)) ∧
        u = W x y - triangle W p q) ∨
      (1 ≤ δ ∧ ‖x‖ ≤ K ∧ u = W x y))

theorem Tested.bound {u : F} {c K δ : ℝ} (h : Tested X Y u c K δ)
    (hc : 0 ≤ c) (hk : 0 ≤ K) (hd : 0 ≤ δ) :
    ‖u‖ ≤ 5 * c * K^2 * δ^4 := by
  obtain ⟨W,x,y,hw,hy,hcase⟩ := h
  have pay (a : X) (b : Y) (i j : ℕ) (ha : ‖a‖ ≤ K * δ^i) (hb : ‖b‖ ≤ K * δ^j)
      (hij : i+j = 4) : ‖W a b‖ ≤ c * K^2 * δ^4 := by
    refine (hw a b).trans ((mul_le_mul (mul_le_mul_of_nonneg_left ha hc) hb
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [← hij, pow_add]
    ring
  rcases hcase with ⟨p,q,hp,hx,hq,rfl⟩ | ⟨hl,hx,rfl⟩
  · rw [stopped]
    refine (norm_add_le _ _).trans ((add_le_add
      (pay _ y 4 0 hx (by simpa using hy) rfl)
      ((norm_sum_le _ _).trans (sum_le_sum (fun i (hi : i ∈ range 4) =>
        pay _ _ i (4-i) (hp i (mem_range.mp hi)) (hq i (mem_range.mp hi))
          (Nat.add_sub_of_le (mem_range.mp hi).le))))).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  · have hx' : ‖x‖ ≤ K * δ^4 :=
      hx.trans (le_mul_of_one_le_right hk (one_le_pow₀ hl))
    exact (pay x y 4 0 hx' (by simpa using hy) rfl).trans
      (by linarith only [show 0 ≤ c * K^2 * δ^4 by positivity])

/-- Assemble the quadratic Layer directly from rooted cost, support and
separate test estimates. The diameter multiplier H may absorb the long
threshold. The actual vector series converges by the rooted estimate. -/
theorem quadratic_localized (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [CompleteSpace F] {d m B C : ℕ} [NeZero d] [NeZero m] {W K H τ : ℝ}
    (hw : 0 ≤ W) (hk : 0 ≤ K) (hh : 0 ≤ H) (ht : 0 ≤ τ)
    (cost : Site (d*m) → ℕ → ℝ) (v : Site (d*m) → ℕ → F)
    (hc : ∀ o n, 0 ≤ cost o n)
    (rooted : ∀ o k, ∑ n ∈ range k, Real.exp (2 * (n : ℝ)) * cost o n ≤ W)
    (test : ∀ o n, Tested X Y (v o n) (cost o n) K (H * (1 + (n : ℝ)) * τ))
    (support : ∀ o n, v o n ≠ 0 → Near m B C n o) :
    Localized (∑ o, ∑' n, v o n) d m B C W (5 * K^2 * H^4 * τ^4) := by
  let l : Layer (d*m) m B C W (5 * K^2 * H^4 * τ^4) := {
    cost := cost
    fee := fun o n => ‖v o n‖
    cost_nonneg := hc
    fee_nonneg := fun _ _ => norm_nonneg _
    budget_nonneg := hw
    factor_nonneg := by positivity
    rooted := rooted
    evaluation := fun o n => ((test o n).bound (hc o n) hk (by positivity)).trans_eq
      (by ring)
    support := fun o n h => support o n (norm_ne_zero_iff.mp h)
  }
  exact ⟨l,v,fun _ _ => rfl,fun o => Summable.of_norm (l.at_root
    (Nat.pos_of_ne_zero (NeZero.ne m)) o),rfl⟩

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.stopped
#print axioms XuGap.Sprint170.Tested.bound
#print axioms XuGap.Sprint170.quadratic_localized
