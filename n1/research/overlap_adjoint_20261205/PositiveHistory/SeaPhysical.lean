import SeaLimit

/-! Physical normalization. Insert the centered term, the original
unit term, both, or neither at a true spectral height. -/

noncomputable section
open scoped Matrix
open Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1500000

variable {n : ℕ} [NeZero n]

/-- The two flags retain the centered part and the unit, respectively. -/
def readBin (U : Config n) (m c : ℝ) (k : Bool × Bool) (v u : Slot n → ℂ) : ℂ :=
  if k.1 then
    if k.2 then binPair U m c v u else binPair U m c v u - unitBin U c v u
  else if k.2 then unitBin U c v u else 0

omit [NeZero n] in
theorem scalar_size (r : ℝ) (x : Slot n → ℂ) :
    rowSize ((r : ℂ) • x)^2 = r^2 * rowSize x^2 := by
  apply Complex.ofReal_injective
  rw [size_square,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,size_square]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

variable (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
include ha

theorem unit_one (c : ℝ) (v u : Slot n → ℂ) :
    binPair U 1 c v u = unitBin U c v u := by
  simpa using raw_centered β 1 U ha zero_lt_one c v u

theorem unit_projected (c : ℝ) (hc : 0 ≤ c) (v u : Slot n → ℂ) :
    unitBin U c v u =
      ((v ᵥ* heightProjection U c) ᵥ* (-charge)) ⬝ᵥ (u ᵥ* heightProjection U c) := by
  have he := two_endpoints β 1 U ha zero_lt_one hc hc v u
  rw [if_pos rfl,unit_one β U ha] at he
  simpa [rawPair,massive] using he.symm

include hm

theorem physical_part (c : ℝ) (v u : Slot n → ℂ) :
    readBin U m c (true,false) v u = ((1-m:ℝ):ℂ) * centeredBin U m c v u := by
  simp [readBin,raw_centered β m U ha hm]

theorem read_skew (c : ℝ) (k : Bool × Bool) (v u : Slot n → ℂ) :
    readBin U m c k v u = -readBin U m c k u v := by
  have a := bin_skew β m U ha hm c v u
  have b := bin_skew β 1 U ha zero_lt_one c v u
  simp only [unit_one β U ha] at b
  rcases k with ⟨c₁,c₂⟩
  cases c₁ <;> cases c₂ <;> simp [readBin,a,b]
  ring

theorem physical_sizes (hm' : m ≤ 1) (v : Slot n → ℂ) :
    rowSize v ≤ rowSize (v ᵥ* (massive U m)⁻¹) ∧
    rowSize (v ᵥ* (massive U m)⁻¹ - v) ≤ rowSize (v ᵥ* (massive U m)⁻¹) := by
  have h : v ᵥ* (massive U m)⁻¹ - v = ((1-m:ℝ):ℂ) • (v ᵥ* centered U m) := by
    rw [inverse_split β m U ha hm,Matrix.vecMul_add,Matrix.vecMul_one,row_scalar,add_sub_cancel_left]
    rfl
  rw [h]
  constructor
  · apply le_of_sq_le_sq _ (size_nonneg _)
    rw [row_conversion β m U ha hm]
    exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _))
  · apply le_of_sq_le_sq _ (size_nonneg _)
    rw [scalar_size,row_conversion β m U ha hm]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (1-m)^2 ≤ 1-m^2)
      (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem read_cap (hm' : m ≤ 1) (c : ℝ) (hc : 0 ≤ c) (k : Bool × Bool)
    (v u : Slot n → ℂ) :
    ‖readBin U m c k v u‖ ≤
      rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c) * rowSize (u ᵥ* heightProjection U c) := by
  have e := two_endpoints β m U ha hm hc hc v u
  rw [if_pos rfl] at e
  have hs := physical_sizes β m U ha hm hm' (v ᵥ* heightProjection U c)
  rw [Matrix.vecMul_vecMul,← projection_inverse β m U ha hm,← Matrix.vecMul_vecMul]
  unfold readBin
  rw [← e,rawPair,← Matrix.vecMul_vecMul,unit_projected β U ha c hc]
  let z := v ᵥ* heightProjection U c
  let x := z ᵥ* (massive U m)⁻¹
  let y := u ᵥ* heightProjection U c
  have hb (a : Slot n → ℂ) (h : rowSize a ≤ rowSize x) :
      ‖(a ᵥ* (-charge)) ⬝ᵥ y‖ ≤ rowSize x * rowSize y := by
    refine (size_dot _ _).trans ?_
    rw [size_charge]
    exact mul_le_mul_of_nonneg_right h (size_nonneg _)
  split
  · split
    · exact hb x le_rfl
    · rw [← sub_dotProduct,← Matrix.sub_vecMul]
      exact hb _ hs.2
  · split
    · exact hb _ hs.1
    · rw [norm_zero]
      exact mul_nonneg (size_nonneg _) (size_nonneg _)

#print axioms XuGap.PositiveHistory.scalar_size
#print axioms XuGap.PositiveHistory.unit_one
#print axioms XuGap.PositiveHistory.unit_projected
#print axioms XuGap.PositiveHistory.physical_part
#print axioms XuGap.PositiveHistory.read_skew
#print axioms XuGap.PositiveHistory.physical_sizes
#print axioms XuGap.PositiveHistory.read_cap

end XuGap.PositiveHistory
