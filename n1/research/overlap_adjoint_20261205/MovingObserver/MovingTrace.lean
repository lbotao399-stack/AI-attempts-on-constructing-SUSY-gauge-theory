import MovingHeight

/-! Low mass on the hot sites is paid by a sum of microscopic centered
inverse strengths. No choice of an eigenbasis as a random variable. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

theorem coordinate_restriction (μ : ℝ) (x : Fine n) (hl : low U μ x = x)
    (i : Slot n) :
    ‖x i‖^2 ≤ rowSize (Pi.single i 1 ᵥ* spectralLow U μ)^2 * ‖x‖^2 := by
  have e : spectralLow U μ *ᵥ ⇑x = ⇑x := by
    rw [low_matrix] at hl
    exact congrArg (fun v : Fine n => ⇑v) hl
  have h := size_dot (Pi.single i 1 ᵥ* spectralLow U μ) ⇑x
  rw [← Matrix.dotProduct_mulVec,e,single_dotProduct,one_mul] at h
  have he : rowSize ⇑x = ‖x‖ := by
    change Real.sqrt (∑ j, ‖x j‖^2) = ‖x‖
    rw [← PiLp.norm_sq_eq_of_L2 _ x,Real.sqrt_sq (norm_nonneg _)]
  rw [he] at h
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

def hotTrace (μ : ℝ) (H : Finset (Site n)) : ℝ :=
  ∑ t ∈ H, ∑ j : Fin 4 × Fin 3, rowSize (Pi.single (t,j) 1 ᵥ* spectralLow U μ)^2

theorem spatial_trace (μ : ℝ) (H : Finset (Site n))
    (x : Fine n) (hl : low U μ x = x) :
    spatial H x ≤ hotTrace U μ H * ‖x‖^2 := by
  simp only [spatial, hotTrace, sum_mul]
  apply sum_le_sum
  intro t _
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum fun j _ => coordinate_restriction U μ x hl (t,j)

def marked (m : ℝ) (Z : Site n → ℝ) (i : Slot n) :=
  Z i.1 * rowSize (Pi.single i 1 ᵥ* centered U m)^2

theorem tilt_trace (β m μ r : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
    (hmμ : m^2 ≤ μ) (hsmall : μ ≤ 1/2) (hr : 0 ≤ r)
    (H : Finset (Site n)) (Z : Site n → ℝ)
    (hn : ∀ t, 0 ≤ Z t) (hh : ∀ t ∈ H, 1 ≤ r * Z t) :
    hotTrace U μ H ≤ 4 * μ * r * ∑ i, marked U m Z i := by
  have hμ := (sq_nonneg m).trans hmμ
  rw [Fintype.sum_prod_type, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ H) (by
    intro t _ _
    exact mul_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (hn t) (sq_nonneg _))))
  apply sum_le_sum
  intro t ht
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  refine (low_strength U β m ha hm μ hsmall hmμ (Pi.single (t,j) 1)).trans ?_
  unfold marked
  dsimp only
  calc
    _ ≤ 4*μ * rowSize (Pi.single (t,j) 1 ᵥ* centered U m)^2 * (r * Z t) :=
      le_mul_of_one_le_right (by positivity) (hh t ht)
    _ = _ := by ring

#print axioms XuGap.MovingObserver.coordinate_restriction
#print axioms XuGap.MovingObserver.spatial_trace
#print axioms XuGap.MovingObserver.tilt_trace

end XuGap.MovingObserver
