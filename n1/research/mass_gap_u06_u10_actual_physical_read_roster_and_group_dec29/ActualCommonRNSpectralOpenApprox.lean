import XuGap.ActualCommonRNSpectralCompactUnitSup
import Mathlib.Topology.MetricSpace.HausdorffDistance
noncomputable section
open Set Filter MeasureTheory Topology
open scoped CompactlySupported
namespace XuGap
/-- For every open physical momentum set O one can monotonically
exhaust its indicator by nonnegative compact original symbols. -/
theorem actualSpectralOpenApprox (O:Set FourMomentum) (hO:IsOpen O):
    ∃ c:ℕ→(C_c(FourMomentum,ℝ)),
      (∀ n p,0≤c n p)∧
      (Monotone fun n p=>ENNReal.ofReal (c n p))∧
      ∀ p,(⨆ n,ENNReal.ofReal (c n p))=O.indicator (fun _=>1) p:=by
  by_cases h:O=univ
  · subst O
    exact ⟨actualCompactUnit,actualCompactUnit_pos,actualCompactUnit_ennMono,fun p=>by simp [actualCompactUnit_ennSup]⟩
  · have hN:Oᶜ.Nonempty:=nonempty_compl.mpr h
    let c:ℕ→(C_c(FourMomentum,ℝ)):=fun n=>{
      toContinuousMap:=⟨fun p=>actualCompactUnit n p*min 1 ((n:ℝ)*Metric.infDist p Oᶜ),by
        apply Continuous.mul (actualCompactUnit n).continuous
        exact continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Oᶜ))⟩
      hasCompactSupport':=by exact (actualCompactUnit n).hasCompactSupport.mul_right }
    have hp (n:ℕ) (p:FourMomentum):0≤c n p:=
      mul_nonneg (actualCompactUnit_pos n p) (le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg))
    have hB(n:ℕ)(p:FourMomentum):c n p≤1:=by
      change actualCompactUnit n p*min 1 ((n:ℝ)*Metric.infDist p Oᶜ)≤1
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (actualCompactUnit_pos n p)).trans (by simpa using actualCompactUnit_le n p)
    refine ⟨c,hp,?_,?_⟩
    · intro n m hnm p
      apply ENNReal.ofReal_le_ofReal
      change actualCompactUnit n p*min 1 ((n:ℝ)*Metric.infDist p Oᶜ)≤actualCompactUnit m p*min 1 ((m:ℝ)*Metric.infDist p Oᶜ)
      have hh:(n:ℝ)≤m:=by exact_mod_cast hnm
      exact mul_le_mul (actualCompactUnit_mono hnm p) (min_le_min_left _ (mul_le_mul_of_nonneg_right hh Metric.infDist_nonneg))
        (le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)) (actualCompactUnit_pos _ _)
    · intro p
      by_cases hpO:p∈O
      · have hd:0<Metric.infDist p Oᶜ := (hO.isClosed_compl.not_mem_iff_infDist_pos hN).mp (by simpa using hpO)
        have he:∀ᶠ n in atTop,c n p=1:=by
          filter_upwards [actualCompactUnit_eventual p,tendsto_natCast_atTop_atTop.eventually
            (eventually_ge_atTop (1/Metric.infDist p Oᶜ))] with n hn hm
          change actualCompactUnit n p*min 1 ((n:ℝ)*Metric.infDist p Oᶜ)=1
          rw [hn,min_eq_left ((div_le_iff₀ hd).mp hm),mul_one]
        rw [indicator_of_mem hpO]
        apply le_antisymm
        · exact iSup_le fun n=>by simpa using ENNReal.ofReal_le_ofReal (hB n p)
        · obtain ⟨n,hn⟩:=he.exists
          exact (show (1:ENNReal)=ENNReal.ofReal (c n p) by simp [hn]).le.trans
            (le_iSup (fun n:ℕ=>ENNReal.ofReal (c n p)) n)
      · have hz(n:ℕ):c n p=0:=by
          change actualCompactUnit n p*min 1 ((n:ℝ)*Metric.infDist p Oᶜ)=0
          rw [Metric.infDist_zero_of_mem (show p∈Oᶜ from hpO),mul_zero,min_eq_right (by norm_num),mul_zero]
        simp [indicator_of_not_mem hpO,hz]
#print axioms XuGap.actualSpectralOpenApprox
end XuGap
