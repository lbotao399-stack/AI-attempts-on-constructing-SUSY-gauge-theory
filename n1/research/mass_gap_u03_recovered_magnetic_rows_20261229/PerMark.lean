import Recovered.Field

/-! One per-mark price for degrees one and two, also when a rate shrinks. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
variable {n k : ℕ} [NeZero n] {a b r t u : ℝ} {s : Selection} {A : Config n}

def coversTwo (n : ℕ) (a u : ℝ) := 1 ≤ rootedWeight a (2*(n:ℝ)) * u^2

def perMark (n : ℕ) (a u : ℝ) := max u (Real.sqrt (rootedWeight a (2*(n:ℝ))))⁻¹

theorem root_pos (n : ℕ) (a : ℝ) : 0 < rootedWeight a (2*(n:ℝ)) := by
  unfold rootedWeight
  positivity

theorem perMark_pos (n : ℕ) (a u : ℝ) : 0 < perMark n a u :=
  lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (root_pos n a))) (le_max_right _ _)

omit [NeZero n] in
theorem covers_of_le (hu : 0 ≤ u) :
    coversTwo n a u ↔ (Real.sqrt (rootedWeight a (2*(n:ℝ))))⁻¹ ≤ u := by
  have e := root_pos n a
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr e)]
  unfold coversTwo
  rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1)
    (mul_nonneg hu (Real.sqrt_nonneg _)),one_pow,mul_pow,Real.sq_sqrt e.le,mul_comm (u^2)]

theorem perMark_covers (n : ℕ) (a u : ℝ) : coversTwo n a (perMark n a u) :=
  (covers_of_le (perMark_pos _ _ _).le).mpr (le_max_right _ _)

theorem exact_price (h : doubleWindow n a) (e : 1 ≤ r) :
    perMark n a (r * (n:ℝ)⁻¹^2) = r * (n:ℝ)⁻¹^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply max_eq_left
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) e)
  apply (covers_of_le (sq_nonneg _)).mp
  rw [coversTwo,← pow_mul,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
  exact h

theorem covers_one (h : coversTwo n a u) (hu : 0 ≤ u) :
    1 ≤ rootedWeight a n * u := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_sq_le_sq _ (mul_nonneg (rootedWeight_nonneg _ _ hn.le) hu)
  rw [one_pow,mul_pow]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [rootedWeight,rootedWeight,mul_pow,sq (Real.exp _),← Real.exp_add,
    show a*(2*(n:ℝ)) = a*n+a*n by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (n:ℝ)]) (Real.exp_nonneg _)

#print axioms XuGap.MagneticGrid.Recovered.coversTwo
#print axioms XuGap.MagneticGrid.Recovered.perMark
#print axioms XuGap.MagneticGrid.Recovered.root_pos
#print axioms XuGap.MagneticGrid.Recovered.perMark_pos
#print axioms XuGap.MagneticGrid.Recovered.covers_of_le
#print axioms XuGap.MagneticGrid.Recovered.perMark_covers
#print axioms XuGap.MagneticGrid.Recovered.exact_price
#print axioms XuGap.MagneticGrid.Recovered.covers_one

end XuGap.MagneticGrid.Recovered
end
