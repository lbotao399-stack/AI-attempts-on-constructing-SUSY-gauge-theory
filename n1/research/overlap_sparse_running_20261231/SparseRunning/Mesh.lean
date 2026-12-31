import SparseRunning.Linear

/-! Logarithmic meshes with arbitrary positive spacing. No estimates are required at the first few radii. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

variable {V : Type*} [NormedAddCommGroup V]

def radius (h : ℝ) (n : ℕ) := Real.exp (h * -(n:ℝ))

theorem radius_pos (h : ℝ) (n : ℕ) : 0 < radius h n := Real.exp_pos _

theorem radius_zero {h : ℝ} (p : 0 < h) :
    Tendsto (radius h) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall (radius_pos h)⟩
  exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).const_mul_atBot p

theorem finish_prefix {a : ℕ → V} {C ρ : ℝ} (p : 0 < ρ) (q : ρ < 1)
    (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ C * ρ ^ n) : Small a := by
  obtain ⟨N,t⟩ := eventually_atTop.1 ha
  obtain ⟨B,b⟩ := ((finite_Iio N).image (fun n => ‖a n‖ / ρ ^ n)).bddAbove
  refine ⟨max C B,ρ,p,q,fun n => ?_⟩
  by_cases late : N ≤ n
  · exact (t n late).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · apply (div_le_iff₀ (by positivity : 0 < ρ ^ n)).1
    exact le_trans (b (mem_image_of_mem _ (mem_Iio.2 (not_le.1 late)))) (le_max_right ..)

end SparseRunning

#print axioms SparseRunning.radius_pos
#print axioms SparseRunning.radius_zero
#print axioms SparseRunning.finish_prefix
