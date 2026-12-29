import XuGap.Sprint22DelayedHeat
import XuGap.Sprint22PeriodEstimate

/-! The AP Radius delay at one fixed period, including the prescribed
integer birth. No claim of a common onset over unbounded volumes. -/
noncomputable section
namespace XuGap.Sprint22
open Real Filter

def birth (L y : ℝ) : ℕ := ⌊log (log y) / (8 * log L)⌋₊

theorem birth_mesh {L y : ℝ} (hL : 2 ≤ L) (hy : 1 ≤ log y) :
    (L ^ (4 * birth L y)) ^ 2 ≤ log y := by
  have hl : 0 < log L := log_pos (by linarith)
  have hd : 0 < 8 * log L := by positivity
  have h : (birth L y : ℝ) * (8 * log L) ≤ log (log y) :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (log_nonneg hy) hd.le))
  have hp : 0 < L := by linarith
  rw [← pow_mul, ← log_le_log_iff (by positivity) (by linarith : 0 < log y), log_pow]
  push_cast
  linarith

theorem birth_growth {L : ℝ} (hL : 2 ≤ L) (t : ℕ) :
    (t : ℝ) + 1 ≤ L ^ (4*t) := by
  have h4 : 2 ≤ L ^ 4 := hL.trans (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0))
  rw [pow_mul]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [show (0 : ℝ) ≤ t by positivity]

/-- In the application J = C' V₀ and a = 1 + x + w₀. The error
exponent J (a + t ℓ) L^(4t), the lost t steps and a margin w all fit
in a single logarithm with a period-dependent coefficient. -/
theorem birth_cost {L y J a ℓ w : ℝ} (hL : 2 ≤ L) (hy : 1 ≤ log y)
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hw : 0 ≤ w) :
    let t := birth L y
    J * (a + t * ℓ) * L ^ (4*t) + w + t * log 2 ≤
      (J * (a + ℓ) + w + log 2) * log y := by
  let t := birth L y
  let z := L ^ (4*t)
  have hz : (t : ℝ) + 1 ≤ z := birth_growth hL t
  have hz2 : z ^ 2 ≤ log y := birth_mesh hL hy
  have hz1 : 1 ≤ z := by linarith [show (0 : ℝ) ≤ t by positivity]
  have ht : (t : ℝ) ≤ log y := by nlinarith
  have hlin : a + t * ℓ ≤ (a + ℓ) * z := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right ha hz1)
      (by rw [mul_comm ℓ]; exact mul_le_mul_of_nonneg_right (by linarith) hℓ)
  have hc : J * (a + t * ℓ) * z ≤ J * (a + ℓ) * log y := by
    calc
      _ ≤ J * ((a + ℓ) * z) * z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hJ) (by linarith)
      _ = J * (a + ℓ) * z ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz2 (by positivity)
  dsimp only
  rw [add_mul, add_mul]
  refine add_le_add (add_le_add hc (le_mul_of_one_le_right hw hy)) ?_
  rw [mul_comm (log 2)]
  exact mul_le_mul_of_nonneg_right ht (log_nonneg (by norm_num))

theorem eventual_log_budget {x ℓ K : ℝ} (hx : 0 < x) (hℓ : 0 < ℓ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ log (x + N * ℓ) ∧
      K * log (x + N * ℓ) ≤ N * log 2 := by
  have ht : Tendsto (fun N : ℕ => x + N * ℓ) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hx.le)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let c := log 2 / (K * (x + ℓ))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [ht.eventually (eventually_ge_atTop (exp 1)),
    ht.eventually (isLittleO_log_id_atTop.bound hc), eventually_ge_atTop 1] with N hy h hN
  have hy' : 0 < x + N * ℓ := by positivity
  have he := (le_log_iff_exp_le hy').mpr hy
  refine ⟨he,?_⟩
  change ‖log (x + N * ℓ)‖ ≤ c * ‖x + N * ℓ‖ at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ log (x + N * ℓ)),
    Real.norm_eq_abs, abs_of_pos hy'] at h
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ K * (c * (x + N * ℓ)) := mul_le_mul_of_nonneg_left h hK.le
    _ ≤ K * (c * (N * (x + ℓ))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith) hc.le) hK.le
    _ = _ := by
      have heq : c * (K * (x + ℓ)) = log 2 := div_mul_cancel₀ _ (by positivity)
      calc
        _ = N * (c * (K * (x + ℓ))) := by ring
        _ = _ := by rw [heq]

/-- The threshold holds eventually at each period on any chosen
increasing sequence of actual depths. Its parameters may depend on the
period. The estimate is uniform in label lists with those same parameters. -/
theorem eventual_heat_delay {L x ℓ J a w : ℝ} (hL : 2 ≤ L) (hx : 0 < x)
    (hℓ : 0 < ℓ) (hJ : 0 ≤ J) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (depth : ℕ → ℕ) (hd : StrictMono depth) :
    ∀ᶠ j in atTop, let N := depth j
                   let t := birth L (x + N * ℓ)
                   J * (a + t * ℓ) * L ^ (4*t) + w ≤ ((N - t : ℕ) : ℝ) * log 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hk : 0 < J * (a + ℓ) + w + log 2 := by positivity
  filter_upwards [hd.tendsto_atTop.eventually (eventual_log_budget hx hℓ hk)] with j hj
  obtain ⟨hy,hb⟩ := hj
  have h := (birth_cost hL hy hJ ha hℓ.le hw).trans hb
  let t := birth L (x + depth j * ℓ)
  have hn : (depth j : ℝ) ≤ ((depth j - t : ℕ) : ℝ) + t := by
    exact_mod_cast (show depth j ≤ depth j - t + t by omega)
  dsimp only
  unfold t at hn
  linarith [mul_le_mul_of_nonneg_right hn hl.le]

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.birth_mesh
#print axioms XuGap.Sprint22.birth_growth
#print axioms XuGap.Sprint22.birth_cost
#print axioms XuGap.Sprint22.eventual_log_budget
#print axioms XuGap.Sprint22.eventual_heat_delay
