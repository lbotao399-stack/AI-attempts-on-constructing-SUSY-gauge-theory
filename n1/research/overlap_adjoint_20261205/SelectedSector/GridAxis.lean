import SelectedSector.Grid

/-! All signed translations are limits of differences in the
literal four-dimensional far grid. The base displacement cancels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


def gridDigit (x : ℝ) (n : ℕ) : Fin (actualFarN n) :=
  ⟨min ⌊x*((n:ℝ)+1)⌋₊ (actualFarN n - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (actualFarN_pos n) Nat.one_pos)⟩

def digitRatio (x : ℝ) (n : ℕ) := ((gridDigit x n:ℕ):ℝ)/((n:ℝ)+1)

theorem digit_limit (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (digitRatio x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  have hd : 0 < (n:ℝ)+1 := by positivity
  have he : x*((n:ℝ)+1) < ((actualFarN n:ℕ):ℝ) := by
    simp only [actualFarN,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sq]
    exact mul_lt_mul_of_pos_right (hn.trans_lt (lt_add_one _)) hd
  have hi := Nat.floor_lt (show 0 ≤ x*((n:ℝ)+1) from mul_nonneg hx hd.le) |>.mpr he
  have h₀ := Nat.floor_le (show 0 ≤ x*((n:ℝ)+1) from mul_nonneg hx hd.le)
  have h₁ := Nat.lt_floor_add_one (x*((n:ℝ)+1))
  have hf : (gridDigit x n:ℕ) = ⌊x*((n:ℝ)+1)⌋₊ := min_eq_left (Nat.le_sub_one_of_lt hi)
  change ‖((gridDigit x n:ℕ):ℝ)/((n:ℝ)+1)-x‖ ≤ 1/((n:ℝ)+1)
  rw [hf,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hd).mpr h₀)),
    neg_sub,sub_le_iff_le_add,←add_div,le_div_iff₀ hd]
  linarith

def gridDigits (x : Fin 4 → ℝ) (n : ℕ) : ActualGridIndex n :=
  (gridDigit (x 0) n,gridDigit (x 1) n,gridDigit (x 2) n,gridDigit (x 3) n)

theorem digits (x : Fin 4 → ℝ) (n : ℕ) (j : Fin 4) :
    actualGridTuple n (gridDigits x n) j = gridDigit (x j) n := by
  fin_cases j <;> rfl

#print axioms XuGap.SelectedSector.gridDigit
#print axioms XuGap.SelectedSector.digitRatio
#print axioms XuGap.SelectedSector.digit_limit
#print axioms XuGap.SelectedSector.gridDigits
#print axioms XuGap.SelectedSector.digits
end XuGap.SelectedSector
