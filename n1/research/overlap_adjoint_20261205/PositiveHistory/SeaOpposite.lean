import SeaWindow

/-! The small factor is the original singular height, even in the
presence of the massive floor. No nonsingular massless assumption. -/

noncomputable section
open scoped Matrix
open Finset XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualD01SpectralProjection
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1800000

variable {n : ℕ} [NeZero n] (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) (hm' : m ≤ 1)
    (v u : Slot n → ℂ) (hv : v ᵥ* chir = -v) (hu : u ᵥ* chir = u)

include ha hm hv hu

theorem opposite_scaled (c : ℝ) (hc : 0 ≤ c) :
    ((m^2 + (1-m^2)*c^2:ℝ):ℂ) * binPair U m c v u =
    ((1-m:ℝ):ℂ) * ((((v ᵥ* heightProjection U c) ᵥ* star (overlap U)) ᵥ* (-charge))
      ⬝ᵥ (u ᵥ* heightProjection U c)) := by
  have e := two_endpoints β m U ha hm hc hc v u
  rw [if_pos rfl] at e
  rw [← e,rawPair,← Matrix.vecMul_vecMul,← smul_eq_mul,← smul_dotProduct,
    ← Matrix.vecMul_smul,height_inverse_row β m U ha hm]
  have h : star (massive U m) = (m:ℂ) • (1 : Op n) +
      ((1-m:ℝ):ℂ) • star (overlap U) := by simp [massive]
  rw [h,Matrix.vecMul_add,row_scalar,row_scalar,Matrix.vecMul_one,Matrix.add_vecMul,
    Matrix.vecMul_smul,Matrix.vecMul_smul,add_dotProduct,smul_dotProduct,smul_dotProduct,
    opposite_zero β U ha c v u hv hu,smul_zero,zero_add,smul_eq_mul]

include hm'

theorem opposite_estimate (c : ℝ) (hc : 0 ≤ c) :
    ‖binPair U m c v u‖ ≤ (1-m) * c *
      (rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c) *
       rowSize ((u ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c)) := by
  let d := m^2 + (1-m^2)*c^2
  have h : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos hm)
    (mul_nonneg (by nlinarith) (sq_nonneg _))
  have h1 := sub_nonneg.mpr hm'
  have e := congrArg norm (opposite_scaled β m U ha hm v u hv hu c hc)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1] at e
  refine le_of_mul_le_mul_left ?_ h
  rw [e]
  refine (mul_le_mul_of_nonneg_left (size_dot _ _) h1).trans_eq ?_
  rw [size_charge,height_star_norm U c hc,
    projected_inverse_norm β m U ha hm hm' c v,projected_inverse_norm β m U ha hm hm' c u]
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt h.le
  calc
    _ = (Real.sqrt d * Real.sqrt d) * ((1-m) * c *
      (rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c) *
       rowSize ((u ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c))) := by dsimp [d]; ring
    _ = _ := by rw [hs]

theorem opposite_window (q : ℝ) (hq : 0 ≤ q) :
    (∑ c ∈ heights U with c ≤ q, ‖binPair U m c v u‖) ≤
      (1-m) * q * (rowSize (v ᵥ* (massive U m)⁻¹) * rowSize (u ᵥ* (massive U m)⁻¹)) := by
  let x := fun c => rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c)
  let y := fun c => rowSize ((u ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c)
  have h1 := sub_nonneg.mpr hm'
  have h2 := mul_nonneg h1 hq
  calc
    _ ≤ ∑ c ∈ heights U with c ≤ q, (1-m) * q * (x c * y c) := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨h,k⟩ := mem_filter.mp hc
      exact (opposite_estimate β m U ha hm hm' v u hv hu c (heights_nonneg U h)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k h1)
          (mul_nonneg (size_nonneg _) (size_nonneg _)))
    _ ≤ ∑ c ∈ heights U, (1-m) * q * (x c * y c) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        mul_nonneg h2 (mul_nonneg (size_nonneg _) (size_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ h2
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ x y).trans_eq ?_
      unfold x y
      rw [size_parseval,size_parseval,Real.sqrt_sq (size_nonneg _),
        Real.sqrt_sq (size_nonneg _)]

theorem kernel_opposite : binPair U m 0 v u = 0 := by
  have h := opposite_estimate β m U ha hm hm' v u hv hu 0 le_rfl
  simpa using h

#print axioms XuGap.PositiveHistory.opposite_scaled
#print axioms XuGap.PositiveHistory.opposite_estimate
#print axioms XuGap.PositiveHistory.opposite_window
#print axioms XuGap.PositiveHistory.kernel_opposite

end XuGap.PositiveHistory
