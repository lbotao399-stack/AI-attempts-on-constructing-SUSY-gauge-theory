import ActualOldFrameExpGauge432
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Actual cos/sinc-square scalar series are entire; compare their
literal coefficients to the standard exponential series, avoiding
sqrt/angle division at zero or an assumed exp identity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open FormalMultilinearSeries NormedSpace
open scoped NNReal ENNReal

def actualFrameSquareCoeff432 (k n:ℕ):ℝ:=
  (-1:ℝ)^n/(Nat.factorial (2*n+k):ℝ)

theorem actualFrameSquareCoeffNorm432 (k n:ℕ):
    ‖actualFrameSquareCoeff432 k n‖≤(Nat.factorial n:ℝ)⁻¹:=by
  unfold actualFrameSquareCoeff432
  rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [one_div]
  have hn:(n.factorial:ℝ)≤((2*n+k).factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le (by omega : n≤2*n+k)
  exact inv_anti₀ (by positivity) hn

theorem actualFrameSquareSeriesRadius432 (k:ℕ):
    (ofScalars ℝ (actualFrameSquareCoeff432 k)).radius=⊤:=by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  have hExp:Summable (fun n:ℕ=>‖NormedSpace.expSeries ℝ ℝ n‖*(r:ℝ)^n):=
    (NormedSpace.expSeries ℝ ℝ).summable_norm_mul_pow
      (by rw [NormedSpace.expSeries_radius_eq_top]; simp)
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ hExp
  intro n
  rw [NormedSpace.expSeries_eq_ofScalars,ofScalars_norm,ofScalars_norm]
  have h:=actualFrameSquareCoeffNorm432 k n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [Real.norm_eq_abs,abs_of_nonneg (show 0≤((n.factorial:ℝ)⁻¹) by positivity)] using h

theorem actualFrameSquareSeriesAnalytic432 (k:ℕ):
    AnalyticOnNhd ℝ (fun s:ℝ=>∑'n,actualFrameSquareCoeff432 k n*s^n) Set.univ:=by
  let p:=ofScalars ℝ (actualFrameSquareCoeff432 k)
  intro s hs
  have hm:s∈Metric.eball (0:ℝ) p.radius:=by
    rw [show p.radius=⊤ from actualFrameSquareSeriesRadius432 k]
    exact edist_lt_top _ _
  have hp:=p.analyticOnNhd s hm
  change AnalyticAt ℝ (ofScalarsSum (E:=ℝ) (actualFrameSquareCoeff432 k)) s at hp
  simpa only [ofScalarsSum_eq_tsum,smul_eq_mul] using hp

theorem actualFrameCosSeriesSmooth432 :
    ContDiff ℝ ⊤ actualFrameCosSeries:=by
  have h:AnalyticOnNhd ℝ actualFrameCosSeries Set.univ:=by
    convert actualFrameSquareSeriesAnalytic432 0 using 1
    funext s
    unfold actualFrameCosSeries actualFrameSquareCoeff432
    apply tsum_congr
    intro n
    rw [Nat.add_zero]
    -- coefficient*power versus literal numerator/power denominator
    ring
  exact h.contDiff

theorem actualFrameSincSeriesSmooth432 :
    ContDiff ℝ ⊤ actualFrameSincSeries:=by
  have h:AnalyticOnNhd ℝ actualFrameSincSeries Set.univ:=by
    convert actualFrameSquareSeriesAnalytic432 1 using 1
    funext s
    unfold actualFrameSincSeries actualFrameSquareCoeff432
    apply tsum_congr
    intro n
    ring
  exact h.contDiff

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameCosSeriesSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualFrameSincSeriesSmooth432
