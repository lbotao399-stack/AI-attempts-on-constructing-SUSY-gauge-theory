import XuGap.NativeStationaryInheritanceWeight947

/-! Pay the actual length of every winding mark before reducing the exponential weight. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947

/-- A complete word of k winding loops has intrinsic radius at least k*n.
The polynomial factor in the original rooted norm helps pay this cost. -/
def window (n k : ℕ) (a : ℝ) : Prop :=
  (n : ℝ)^2 ≤ rootedWeight a (k * (n : ℝ))

variable {n k : ℕ} [NeZero n] {a b r : ℝ}

theorem window_log :
    window n k a ↔
      2*Real.log n - Real.log (1+(k:ℝ)*n) ≤ a*((k:ℝ)*n) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold window rootedWeight
  rw [←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem window_of_rate (hk : 0 < k) (ha : Real.log n ≤ a*((k:ℝ)*n)) :
    window n k a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : (n:ℝ) ≤ (k:ℝ)*n := le_mul_of_one_le_left (by positivity) hk'
  have e : (n:ℝ) ≤ Real.exp (a*((k:ℝ)*n)) := (Real.log_le_iff_le_exp (by positivity)).mp ha
  unfold window rootedWeight
  rw [sq]
  exact mul_le_mul (by linarith only [h]) e (by positivity) (by positivity)

theorem window_late (hk : 0 < k) (ha : 0 < a) (hd : 4 ≤ (a*(k:ℝ))^2*n) :
    window n k a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  apply window_of_rate hk
  rw [Real.log_le_iff_le_exp (by positivity)]
  have t : 0 ≤ a*((k:ℝ)*n)/2 := by positivity
  have b := Real.add_one_le_exp (a*((k:ℝ)*n)/2)
  calc
    (n:ℝ) ≤ (a*((k:ℝ)*n)/2)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ (n:ℝ) by positivity)]
    _ ≤ (Real.exp (a*((k:ℝ)*n)/2))^2 := pow_le_pow_left₀ t (by linarith only [b]) _
    _ = _ := by rw [sq,← Real.exp_add]; congr 1; ring

theorem window_raise (h : window n k a) (hb : a ≤ b) :
    window n k b :=
  window_log.mpr (window_log.mp h |>.trans (mul_le_mul_of_nonneg_right hb (by positivity)))

theorem window_pays (h : window n k a) (ha : 0 ≤ a)
    (hr : (k:ℝ)*n ≤ r) : 1 ≤ rootedWeight a r * (n:ℝ)⁻¹^2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  exact le_trans h (rootedWeight_mono _ _ _ ha (by positivity) hr)

theorem unit_pays (ha : 0 ≤ a) (hr : 0 ≤ r) : 1 ≤ rootedWeight a r := by
  simpa [rootedWeight] using rootedWeight_mono a 0 r ha le_rfl hr

#print axioms XuGap.MagneticGrid.Recovered.window
#print axioms XuGap.MagneticGrid.Recovered.window_log
#print axioms XuGap.MagneticGrid.Recovered.window_of_rate
#print axioms XuGap.MagneticGrid.Recovered.window_late
#print axioms XuGap.MagneticGrid.Recovered.window_raise
#print axioms XuGap.MagneticGrid.Recovered.window_pays
#print axioms XuGap.MagneticGrid.Recovered.unit_pays

end XuGap.MagneticGrid.Recovered
end
