import NativeRates

/-!
# A single constant before choosing the side of the magnetic torus
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

variable {n : ℕ} [NeZero n] {D W g b : ℝ}

theorem scale_half (a : ℝ) (h : 2*a ≤ n) : a*(n:ℝ)⁻¹^2 ≤ 1/2 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  rw [inv_pow,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [h,hn]

theorem graph_fraction (p : 0 ≤ b) (q : b ≤ 1/2) : b*b/(1-b*b) ≤ b := by
  have c : b*b ≤ 1/2*b := mul_le_mul_of_nonneg_right q p
  have t : 0 < 1-b*b := by nlinarith
  apply (div_le_iff₀ t).mpr
  rw [mul_comm b (1-b*b)]
  exact c.trans (mul_le_mul_of_nonneg_right (by linarith : 1/2 ≤ 1-b*b) p)

theorem graph_linear (a : ℝ) (ha : 0 ≤ a) (p : 0 ≤ b) (q : b ≤ 1/2) :
    2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b) ≤ (3+(a+1)^2)*b := by
  have c : b*b ≤ b := mul_le_of_le_one_right p (by linarith)
  have h : a+b ≤ a+1 := by linarith
  have t : 0 < 1-b*b := by linarith
  have e : (a+b)*(b*b/(1-b*b))*(a+b) ≤ (a+1)*b*(a+1) := by
    have r := graph_fraction p q
    gcongr
  linarith only [c,e]

def totalPrice (D W : ℝ) := signPrice D + (3+(projectionPrice+1)^2)*graphPrice W

def nativeTime (D W : ℝ) (n : ℕ) : Prop := 2*loss D ≤ n ∧ 2*graphPrice W ≤ n

theorem native_delay (D W : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → nativeTime D W n := by
  obtain ⟨N,r⟩ := exists_nat_gt (max (2*loss D) (2*graphPrice W))
  exact ⟨N, fun _ hn => max_le_iff.mp (r.le.trans (Nat.cast_le.mpr hn))⟩

theorem loss_ready (h : nativeTime D W n) : loss (D*(n:ℝ)⁻¹^2) ≤ 1/2 := by
  rw [loss_scale]
  exact scale_half _ h.1

theorem graph_ready (h : nativeTime D W n) :
    graphPrice (W*(n:ℝ)⁻¹^2) ≤ 1/2 := by
  refine le_trans ?_ (scale_half _ h.2)
  unfold graphPrice
  exact le_of_eq (by ring)

theorem graph_small (h : nativeTime D W n) (hD : 0 ≤ D) (hW : 0 ≤ W) :
    let a := projectionPrice
    let b := graphPrice (W*(n:ℝ)⁻¹^2)
    2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b) ≤ totalPrice D W*(n:ℝ)⁻¹^2 := by
  refine (graph_linear _ projectionPrice_pos.le (graphPrice_nonneg (by positivity))
    (graph_ready h)).trans ?_
  rw [totalPrice,add_mul (signPrice D)]
  apply le_add_of_nonneg_of_le (mul_nonneg (signPrice_nonneg hD) (sq_nonneg _))
  unfold graphPrice
  exact le_of_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.scale_half
#print axioms XuGap.MagneticGrid.graph_fraction
#print axioms XuGap.MagneticGrid.graph_linear
#print axioms XuGap.MagneticGrid.native_delay
#print axioms XuGap.MagneticGrid.loss_ready
#print axioms XuGap.MagneticGrid.graph_ready
#print axioms XuGap.MagneticGrid.graph_small
