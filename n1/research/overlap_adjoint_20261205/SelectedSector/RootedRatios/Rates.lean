import RootedRatios.Rest

/-! The site activity absorbs the size of the excluded set through one power of the actual connected cover weight. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 (Site)
open IndependentRatios (Vacuum Inserted Separated)
open RatioGas (attached pointed volume)
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
    (D S : Finset (Site m)) (z : Site m)
    (b : Finset I → ℂ) {r : ℕ} {R : ℝ}
    (h : Vacuum A r 1 R b)

theorem ball (r : ℕ) : 1 ≤ volume r := by
  unfold RatioGas.volume
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r])

theorem rate (s : volume r * R ≤ 1/2) : 2*R ≤ (volume r)⁻¹ := by
  rw [← one_div,le_div_iff₀ (RatioGas.positive r)]
  nlinarith

theorem half (a : 0 < R) (s : volume r * R ≤ 1/2) : R ≤ 1/2 :=
  (le_mul_of_one_le_left a.le (ball r)).trans s

theorem absorb (s : volume r * R ≤ 1/2) (T : Finset (Site m)) :
    2*R*T.card ≤ 1*(OccupiedCover.coverNumber r T:ℝ) := by
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right (rate s) (Nat.cast_nonneg _)).trans (ConnectedGas.price_le r _)

theorem step {a b : ℂ} (p : 0 < R) (small : R ≤ 1/2) (hb : b ≠ 0)
    (near : ‖a-b‖ ≤ R*‖b‖) :
    a ≠ 0 ∧ ‖b‖ ≤ Real.exp (2*R)*‖a‖ ∧ ‖a-b‖ ≤ (Real.exp (2*R)-1)*‖a‖ := by
  have u : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have v := (norm_sub_norm_le b a).trans ((norm_sub_rev b a).le.trans near)
  have w : (1-R)*‖b‖ ≤ ‖a‖ := by linarith
  have pa := (mul_pos (by linarith : 0 < 1-R) u).trans_le w
  have t : ‖b‖ ≤ (1+2*R)*‖a‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1+2*R))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left u.le (by nlinarith)
  have e : 1+2*R ≤ Real.exp (2*R) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine ⟨norm_pos_iff.mp pa,t.trans (mul_le_mul_of_nonneg_right e pa.le),near.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left t p.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) pa.le

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.ball
#print axioms XuGap.RootedRatios.rate
#print axioms XuGap.RootedRatios.half
#print axioms XuGap.RootedRatios.absorb
#print axioms XuGap.RootedRatios.step
