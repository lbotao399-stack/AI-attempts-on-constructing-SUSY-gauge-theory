import Recovered.PerMark

/-! A local and a winding reading still give the full quadratic power. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
variable {n k : ℕ} [NeZero n] {a b r t u : ℝ} {s : Selection} {A : Config n}
variable {M : Type} {f : M → ℝ} {z : M → LoopSlot n}

theorem one_factor (d : small A u) (ha : 0 ≤ a) (h : coversTwo n a u)
    (x : M) (hr : 0 ≤ r) (v : (z x).long = true → (n:ℝ) ≤ r) :
    ‖sample A z x‖ ≤ rootedWeight a r * u := by
  cases e : (z x).long with
  | false => exact (d.2 _ e).trans (le_mul_of_one_le_left d.1 (unit_pays ha hr))
  | true => exact (loop_absolute _ _).trans ((covers_one h d.1).trans
      (mul_le_mul_of_nonneg_right (rootedWeight_mono _ _ _ ha (by positivity) (v e)) d.1))

theorem local_pair (d : small A u) (ha : 0 ≤ a) (h : coversTwo n a u)
    (x y : M) (hr : 0 ≤ r) (e : (z x).long = false)
    (v : (z y).long = true → (n:ℝ) ≤ r) :
    ‖sample A z x‖ * ‖sample A z y‖ ≤ rootedWeight a r * u^2 := by
  rw [sq,mul_left_comm (rootedWeight _ _)]
  exact mul_le_mul (d.2 _ e) (one_factor d ha h y hr v) (norm_nonneg _) d.1

theorem two_factor (d : small A u) (ha : 0 ≤ a) (h : coversTwo n a u)
    (x y : M) (hx : 0 ≤ f x) (hy : 0 ≤ f y)
    (v : ∀ m, (z m).long = true → (n:ℝ) ≤ f m)
    (w : f x + f y ≤ r) :
    ‖sample A z x‖ * ‖sample A z y‖ ≤ rootedWeight a r * u^2 := by
  have hr := (add_nonneg hx hy).trans w
  by_cases e : (z x).long = false
  · exact local_pair d ha h x y hr e (fun t => (v y t).trans (by linarith only [hx,w]))
  by_cases j : (z y).long = false
  · rw [mul_comm]
    exact local_pair d ha h y x hr j (fun t => (v x t).trans (by linarith only [hy,w]))
  have s : 2*(n:ℝ) ≤ r := by
    linarith only [v x (Bool.eq_true_of_not_eq_false e),v y (Bool.eq_true_of_not_eq_false j),w]
  exact (mul_le_one₀ (loop_absolute _ _) (norm_nonneg _) (loop_absolute _ _)).trans
    (h.trans (mul_le_mul_of_nonneg_right (rootedWeight_mono _ _ _ ha (by positivity) s)
      (sq_nonneg _)))

#print axioms XuGap.MagneticGrid.Recovered.one_factor
#print axioms XuGap.MagneticGrid.Recovered.local_pair
#print axioms XuGap.MagneticGrid.Recovered.two_factor

end XuGap.MagneticGrid.Recovered
end
