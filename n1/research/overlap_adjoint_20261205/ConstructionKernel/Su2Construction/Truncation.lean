import Su2Construction.Definitions
import Su2Construction.Coefficient
import Mathlib.Topology.Instances.ENat

/-! Finite sums at every natural cutoff. At the endpoint the actual sign
series is recovered. Clipping only provides continuity off the support. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open ActualU1PolarityConvergenceU01

theorem cutoff_countable : FirstCountableTopology ℕ∞ := by
  constructor
  intro x
  by_cases h : x = ⊤
  · rw [h,nhds_top_order]
    infer_instance
  · rw [ENat.nhds_eq_pure h]
    infer_instance

theorem cutoff_limit : Tendsto (fun j : ℕ => (j : ℕ∞)) atTop (𝓝 ⊤) :=
  ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun j =>
    (eventually_gt_atTop j).mono fun _ h => ENat.coe_lt_coe.mpr h

theorem cutoff_clopen (j : ℕ) : IsClopen (Set.Ioi (j : ℕ∞)) := by
  refine ⟨?_,isOpen_Ioi⟩
  rw [← isOpen_compl_iff,Set.compl_Ioi]
  have e : Set.Iic (j : ℕ∞) = Set.Iio ((j : ℕ∞) + 1) :=
    Set.ext fun _ => (ENat.lt_add_one_iff (ENat.coe_ne_top _)).symm
  rw [e]
  exact isOpen_Iio

variable {n : ℕ} [NeZero n]

def extendedSum (L : ℕ∞) (U : Config n) : Op n :=
  ∑' j : ℕ, if (j : ℕ∞) < L then
    (signCoeff j : ℂ) • (clippedSlack (wilsonH U))^j else 0

def extendedKernel (L : ℕ∞) (U : Config n) (m : ℝ) : Op n :=
  charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (1 + chir *
    (((1/16:ℂ) • wilsonH U) * extendedSum L U))))

theorem extendedSum_continuous :
    Continuous (Function.uncurry (extendedSum (n := n))) := by
  change Continuous (fun p : ℕ∞ × Config n => ∑' j : ℕ, if (j : ℕ∞) < p.1 then
    (signCoeff j : ℂ) • (clippedSlack (wilsonH p.2))^j else 0)
  apply continuous_tsum (u := fun j => (1023/1024:ℝ)^j)
  · intro j
    have h : Continuous (fun p : ℕ∞ × Config n =>
        (signCoeff j : ℂ) • (clippedSlack (wilsonH p.2))^j) :=
      continuous_const.smul ((clippedSlack_continuous.comp
        (wilsonH_continuous.comp continuous_snd)).pow j)
    refine (((cutoff_clopen j).preimage continuous_fst).continuous_indicator h).congr ?_
    intro p
    by_cases hj : (j : ℕ∞) < p.1 <;> simp [Set.indicator, hj]
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro j p
    split
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg j)]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one j)).trans
        (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) (clippedSlack_norm _) _)
    · rw [norm_zero]
      positivity

theorem extendedKernel_continuous (m : ℝ) :
    Continuous (fun p : ℕ∞ × Config n => extendedKernel p.1 p.2 m) := by
  unfold extendedKernel
  exact continuous_const.mul (continuous_const.add (continuous_const.smul
    (continuous_const.smul (continuous_const.add (continuous_const.mul
      ((continuous_const.smul (wilsonH_continuous.comp continuous_snd)).mul
        extendedSum_continuous))))))

theorem extendedKernel_nat (β m : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) (L : ℕ) :
    extendedKernel L U m = partialKernel L U m := by
  have e : extendedSum L U =
      ∑ j ∈ Finset.range L, (signCoeff j : ℂ) • (slack (wilsonH U))^j := by
    unfold extendedSum
    rw [tsum_eq_sum (s := Finset.range L)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos (ENat.coe_lt_coe.mpr (Finset.mem_range.mp hj)),
        clippedSlack_eq _ (actual_slack_admitted β U h)]
    · intro j hj
      simp only [ENat.coe_lt_coe, ← Finset.mem_range, if_neg hj]
  rw [extendedKernel,e]
  rfl

theorem extendedKernel_top (β m : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) :
    extendedKernel ⊤ U m = majoranaMatrix U m := by
  simp only [extendedKernel, extendedSum, if_pos (ENat.coe_lt_top _),
    clippedSlack_eq _ (actual_slack_admitted β U h),majoranaMatrix,massive,overlap,polarity]

end XuGap.Su2Construction
end
