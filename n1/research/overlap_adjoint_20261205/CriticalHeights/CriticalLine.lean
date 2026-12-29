import SeaFlags

/-! At every original height the factor c cancels the inverse.
This includes the zero block of the original Dirac operator. -/

noncomputable section
open scoped Matrix
open Finset Overlap.SeaMass XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualD01SpectralProjection XuGap.ActualU2GWAlgebra
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1400000

variable {n : ℕ} [NeZero n] (β m : ℝ) (U : Config n)
  (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (hm' : m ≤ 1)
include ha hm

theorem height_inverse_cap (c : ℝ) (hc : 0 ≤ c) (v : Slot n → ℂ) :
    c * rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c) ≤
      rowSize (v ᵥ* heightProjection U c) := by
  let z := v ᵥ* heightProjection U c
  let y := z ᵥ* (massive U m)⁻¹
  have e : (v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c = y := by
    dsimp [y,z]
    rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,projection_inverse β m U ha hm]
  have h : rowSize (y ᵥ* star (overlap U)) ^ 2 = rowSize (y ᵥ* overlap U) ^ 2 := by
    apply Complex.ofReal_injective
    rw [size_matrix,size_matrix,star_star,actual_overlap_normal β U ha]
  have e' := height_star_norm U c hc (v ᵥ* (massive U m)⁻¹)
  rw [e] at e'
  rw [e,← e']
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [h,inverse_row_energy β m U ha hm (v ᵥ* heightProjection U c)]
  have he := disjoint_energy β U ha y
  change rowSize (y ᵥ* overlap U)^2 ≤ m^2 * rowSize y^2 +
    (1-m^2) * rowSize (y ᵥ* overlap U)^2
  rw [← he]
  nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (rowSize (y ᵥ* (1-overlap U))))]

include hm'

theorem weighted_line (k : ℝ → Bool × Bool) (v u : Slot n → ℂ)
    (w : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ c ∈ heights U, 0 ≤ w c ∧ w c ≤ L*c) :
    (∑ c ∈ heights U, w c * ‖readBin U m c (k c) v u‖) ≤ L * (rowSize v * rowSize u) := by
  calc
    _ ≤ ∑ c ∈ heights U, L *
        (rowSize (v ᵥ* heightProjection U c) * rowSize (u ᵥ* heightProjection U c)) := by
      apply sum_le_sum
      intro c hc
      have h := heights_nonneg U hc
      refine (mul_le_mul (hw c hc).2 (read_cap β m U ha hm hm' c h (k c) v u)
        (norm_nonneg _) ((hw c hc).1.trans (hw c hc).2)).trans ?_
      rw [mul_assoc L c,← mul_assoc c]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (height_inverse_cap β m U ha hm c h v) (size_nonneg _)) hL
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
      rw [size_parseval,size_parseval,Real.sqrt_sq (size_nonneg _),Real.sqrt_sq (size_nonneg _)]

omit ha hm hm'

variable {Ω : Type*} (s : ActualU1ResidualStage) (links : Ω → s.reference.gaugeConfig)
  (d : ℕ) (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)

/-- Both bounds refer to the very same signed entry of the original matching.
The position supplying the inverse strength is independent of the draw. -/
theorem marked_position (hr : 0 < s.rho) (p : Plan d) (i : Fin d) :
    ∃ j : Fin (2*d), ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      ∀ R L : ℝ, 0 ≤ L → (∀ l, rowSize (z ω l) ≤ R) →
      ∀ w : ℝ → ℝ, (∀ c ∈ heights (links ω), 0 ≤ w c ∧ w c ≤ L*c) →
      (∑ c ∈ heights (links ω), ‖flagged s links d z k p ω i c‖) ≤
        strength s links (fun t => z t j) ω * R ∧
      (∑ c ∈ heights (links ω), w c * ‖flagged s links d z k p ω i c‖) ≤ L * R^2 := by
  obtain ⟨j,l,h⟩ := positions d p id i
  refine ⟨j,fun ω had R L hL hz w hw => ?_⟩
  have h1 := (read_price _ _ _ had (residual_mass_pos s hr) s.mass_le_one
    (fun c => k p ω c j l) (z ω j) (z ω l)).trans
    (mul_le_mul_of_nonneg_left (hz l) (size_nonneg _))
  have h2 := (weighted_line _ _ _ had (residual_mass_pos s hr) s.mass_le_one
    (fun c => k p ω c j l) (z ω j) (z ω l) w hL hw).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (hz j) (hz l) (size_nonneg _) ((size_nonneg _).trans (hz j))) hL)
  rcases h with h|h <;>
    simpa only [flagged,h,norm_neg,strength,ActualU1ResidualStage.D,sq] using And.intro h1 h2

#print axioms XuGap.PositiveHistory.height_inverse_cap
#print axioms XuGap.PositiveHistory.weighted_line
#print axioms XuGap.PositiveHistory.marked_position

end XuGap.PositiveHistory
