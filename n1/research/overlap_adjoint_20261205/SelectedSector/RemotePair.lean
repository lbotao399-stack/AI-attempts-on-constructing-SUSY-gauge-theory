import SelectedSector.SlabPair
import XuGap.OriginalU06RationalHeatExact851

/-! The positive Euclidean waiting time projects onto the full
ground subspace. Exact threshold atoms at zero are retained. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem step_zero : euclideanStep S 0 = 1 := by
  rw [euclideanStep,Nat.cast_zero]
  exact originalU06HeatOp_zero851 S

theorem step_ground (u : H) :
    Tendsto (fun n => euclideanStep S n u) atTop (𝓝 (S.cut 0 u)) := by
  refine S.strong (fun n : ℕ => originalWordHeatSymbol851 n) (energySymbol 0)
    (fun _ => originalWordHeatBounded851 (Nat.cast_nonneg _))
    (energySymbol_bounded _) (K:=2) ?_ ?_ u
  · intro i p
    exact (norm_sub_le _ _).trans ((add_le_add
      (originalWordHeatUnit851 (Nat.cast_nonneg i) p) (energySymbol_unit 0 p)).trans_eq (by norm_num))
  intro p
  by_cases hp : p.1 ≤ 0
  · simp only [originalWordHeatSymbol851,energySymbol,if_pos hp,max_eq_right hp,mul_zero,
      Real.exp_zero,Complex.ofReal_one]
    exact tendsto_const_nhds
  · have h := lt_of_not_ge hp
    have h₀ : ‖(Real.exp (-p.1) : ℂ)‖ < 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
    rw [energySymbol,if_neg hp]
    refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h₀).congr' (Eventually.of_forall fun n => ?_)
    change (Real.exp (-p.1) : ℂ)^n = originalWordHeatSymbol851 n p
    rw [originalWordHeatSymbol851,max_eq_left h.le,←Complex.ofReal_pow,←Real.exp_nat_mul]
    simp only [mul_neg,neg_mul]

theorem step_weight (u : H) :
    Tendsto (fun n => ⟪u,euclideanStep S n u⟫_ℂ) atTop
      (𝓝 ((‖S.cut 0 u‖^2 : ℝ) : ℂ)) := by
  have e : ⟪u,S.cut 0 u⟫_ℂ = ((‖S.cut 0 u‖^2 : ℝ) : ℂ) := by
    rw [←(S.cut_band 0).idem u,←(S.cut_band 0).hermitian,(S.cut_band 0).idem]
    simpa using (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (S.cut 0 u))
  rw [←e]
  exact tendsto_const_nhds.inner (step_ground S u)

#print axioms XuGap.SelectedSector.step_zero
#print axioms XuGap.SelectedSector.step_ground
#print axioms XuGap.SelectedSector.step_weight
end XuGap.SelectedSector
