import Su2Joint.Initial

/-! Explicit unnormalized cost for all masses, with the sharper specialization on the physical unit interval. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU2GaugeMass

variable (r : FixedRegulator) (m : ℝ)

theorem initial_cost {L : ℝ}
    (bound : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → ‖difference U m‖ ≤ L) :
    (actual r m).cost ≤ Real.exp
      ((6*Real.log 2 + 6*r.beta - 12 + 24*L) * (r.geometry.n:ℝ)^4) := by
  apply uniform_le
  intro U
  change exterior _ (initial r m U) ≤ _
  by_cases hu : gaugeDensity r.beta U = 0
  · simp only [initial,hu,Complex.ofReal_zero,zero_mul,zero_smul,exterior_zero]
    exact (Real.exp_pos _).le
  rw [initial,exterior_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative _ _),norm_pow,Complex.norm_ofNat]
  have h := (weight_cost (difference U m)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound U hu) (by norm_num))
      (by positivity)))
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (gauge_bound r.beta_nonneg U) (by positivity))
    h (nonnegative _ _) (by positivity)).trans_eq
  have hp (k : ℕ) : (2:ℝ)^k = Real.exp ((k:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [hp,← Real.exp_add,← Real.exp_add]
  push_cast
  congr 1
  ring

theorem all_mass : (actual r m).cost ≤ Real.exp
    ((6*Real.log 2 + 6*r.beta - 12 + 24*((|m-3| + |m-1|)/2)) * (r.geometry.n:ℝ)^4) :=
  initial_cost _ _ (fun _ h => difference_norm h m)

theorem sharp_cost (hm : m ∈ Set.Icc (0:ℝ) 1) : (actual r m).cost ≤ Real.exp
    ((6*Real.log 2 + 6*r.beta - 12 + 24*(2-m)) * (r.geometry.n:ℝ)^4) :=
  initial_cost _ _ (fun _ h => difference_small h hm)

theorem physical_cost (hm : m ∈ Set.Icc (0:ℝ) 1) : (actual r m).cost ≤ Real.exp
    ((36 + 6*r.beta + 6*Real.log 2) * (r.geometry.n:ℝ)^4) := by
  apply (sharp_cost r m hm).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hm.1]) (by positivity))

theorem tower_actual (j : ℕ) :
    (tower r j (actual (refined r j) m)).physical =
      iterateBlock r j (microscopic (refined r j) m 1 (μ:=1) ⟨_,Presentation.unit _ _⟩) := by
  rw [tower_physical,actual_physical]

theorem tower_actual_cost (j : ℕ) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    (tower r j (actual (refined r j) m)).cost ≤ Real.exp
      ((81^j * (6*Real.log 2 + 6*r.beta - 12 + 24*(2-m))) * (r.geometry.n:ℝ)^4) := by
  rw [← extensive]
  have h := sharp_cost (refined r j) m hm
  rw [(refinement r j).2.2] at h
  exact (tower_cost _ _ _).trans h

end XuGap.Su2Construction.Joint
end
