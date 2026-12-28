import LogDelay

/-!
# The least power of three in the auxiliary period prescription
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Filter Topology
variable {x C r : ℝ} {n : ℕ}
variable {i l : ℕ}

def qualifies (x : ℝ) (i l : ℕ) : Prop := targetSide x ≤ ((32*3^i*3^l:ℕ):ℝ)

theorem qualifying (x : ℝ) (i : ℕ) : ∃ l, qualifies x i l := by
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (targetSide x) (by norm_num : (1:ℝ)<3)
  refine ⟨k,?_⟩
  have b := Nat.le_mul_of_pos_left (3^k) (by positivity : 0 < 32*3^i)
  exact h.le.trans (by exact_mod_cast b)

def periodIndex (x : ℝ) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (qualifying x i)

theorem least_period (x : ℝ) (i : ℕ) :
    qualifies x i (periodIndex x i) ∧ ∀ l, l < periodIndex x i → ¬qualifies x i l := by
  classical
  exact ⟨Nat.find_spec (qualifying x i),fun _ e => Nat.find_min (qualifying x i) e⟩

theorem strict_period (h : ((32*3^i*3^l:ℕ):ℝ) < targetSide x) : l < periodIndex x i := by
  by_contra! b
  have u := Nat.pow_le_pow_right (by decide : 0 < 3) b
  have t := Nat.mul_le_mul_left (32*3^i) u
  exact not_le_of_gt h ((least_period x i).1.trans (Nat.cast_le.mpr t))

theorem terminal_side (h : 0 < periodIndex x i) :
    targetSide x ≤ ((32*3^i*3^(periodIndex x i):ℕ):ℝ) ∧
    ((32*3^i*3^(periodIndex x i):ℕ):ℝ) < 3*targetSide x := by
  refine ⟨(least_period x i).1,?_⟩
  have u : ((32*3^i*3^(periodIndex x i-1):ℕ):ℝ) < targetSide x :=
    lt_of_not_ge ((least_period x i).2 _ (by omega))
  have b := mul_lt_mul_of_pos_left u (by norm_num : (0:ℝ) < 3)
  convert b using 1
  have w : (3:ℕ)^(periodIndex x i) = 3^(periodIndex x i-1)*3 := by
    rw [← pow_succ,Nat.sub_add_cancel h]
  rw [w]
  push_cast
  ring

theorem period_delay (C : ℝ) (L : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ C*blockRadius x →
      L < periodIndex x i := by
  filter_upwards [side_late (|C| * 3^L) 1] with x h
  intro i b
  apply strict_period
  rw [Nat.cast_mul (32*3^i),Nat.cast_pow]
  push_cast
  rw [pow_one] at h
  apply lt_of_le_of_lt _ h
  calc
    _ ≤ (|C| * (1+(blockRadius x:ℝ))) * (3:ℝ)^L := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have y := b.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _))
      push_cast at y
      linarith only [y,abs_nonneg C]
    _ = _ := by ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.qualifying
#print axioms XuGap.MagneticGrid.least_period
#print axioms XuGap.MagneticGrid.strict_period
#print axioms XuGap.MagneticGrid.terminal_side
#print axioms XuGap.MagneticGrid.period_delay
