import SelectedSector.FlatPatch

/-! The source estimate with the one-quarter word budget
implies the patch condition. It is enough to match the terminal
density in measure just inside the original open patch. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open MagneticGrid
open ActualFiniteSU2OverlapU01 (Config linkMeasure)
variable {S : MagneticScales} [NeZero S.n] {C a r W : ℝ}
    {f error : ℕ → Config S.n → ℝ}

theorem unmarked_patch (h : VacuumTime S C a r W)
    (err : TendstoInMeasure ((linkMeasure S.n).restrict (patch 1 ((S.n:ℝ)⁻¹^2))) error atTop 0)
    (fit : ∀ᵐ V ∂(linkMeasure S.n).restrict (patch 1 ((S.n:ℝ)⁻¹^2)),
      ∀ t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2), ∀ᶠ N in atTop,
        Nonempty (Unmarked h t (f N V + error N V))) :
    flatPatch S f := by
  have ha : (1:ℝ)/4 < Real.log 2 := by
    have hr := Real.add_one_le_exp (-Real.log 2)
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)] at hr
    linarith only [hr]
  have hp := patch_positive (1:Config S.n) (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) 2)
  have hs : linkMeasure S.n (patch 1 ((S.n:ℝ)⁻¹^2)) ≠ 0 :=
    fun hz => hp.ne' (by rw [measureReal_def,hz,ENNReal.toReal_zero])
  intro c hc
  refine ⟨id,strictMono_id,_,hs,fun j => error (c j),
    fun ε hε => (err ε hε).comp hc.tendsto_atTop,?_⟩
  filter_upwards [fit,ae_restrict_mem (patch_measurable _ _)] with V hV t
  refine ⟨t,_,ha,-S.C*(1+S.x)*(S.n:ℝ)^4,?_⟩
  filter_upwards [hc.tendsto_atTop.eventually (hV t)] with j hj
  obtain ⟨z⟩ := hj
  exact ⟨C,a,r,W,h,from_unmarked z⟩

#print axioms XuGap.SelectedSector.unmarked_patch
end XuGap.SelectedSector
