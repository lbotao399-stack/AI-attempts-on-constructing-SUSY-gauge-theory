import D4Bridge.PhysicalStress

/-! The arbitrary compact support of a smeared generator fits in one
box. The wall-local functional then satisfies the fixed hook locality law. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ContDiff ENat
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {K : Set Momentum} {r R : ℝ}

theorem chart_support {f : Hook.S} {x : Momentum}
    (hx : x ∈ tsupport (toChartTest f).val) : coordinates x ∈ tsupport f.val := by
  have h : tsupport (toChartTest f).val ⊆ coordinates ⁻¹' tsupport f.val := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage coordinates.continuous)
    exact fun _ hy => subset_closure hy
  exact h hx

theorem chart_apart {f : Hook.S} (h : Hook.Apart r f) (hk : K ⊆ localCone r) :
    apart (tsupport (toChartTest f).val) K := by
  intro x hx y hy
  have hb : Hook.InBox r (coordinates y) := by
    have e := hk hy
    change ‖timePart y‖ + ‖spatialPart y‖ ≤ r at e
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans e,
      (le_add_of_nonneg_left (norm_nonneg _)).trans e⟩
  have hlt : ‖timePart (x-y)‖ < ‖spatialPart (x-y)‖ := by
    rw [map_sub,map_sub]
    exact h _ (chart_support hx) _ hb
  have he : ‖x-y‖^2 = ‖timePart (x-y)‖^2 + ‖spatialPart (x-y)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  have e : (x 0-y 0)^2 = ‖timePart (x-y)‖^2 := (sq_abs _).symm
  rw [he,e,two_mul]
  exact add_lt_add_left (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)) _

def lowered (B : RaisedStress Y K) (j k : Fin 4) : Hook.Read Y :=
  Hook.sg k • (B.T j k).comp toChartTest

theorem lowered_local (B : RaisedStress Y K) (h : K ⊆ localCone r) (j k : Fin 4) :
    Hook.Local r (lowered B j k) := by
  intro f hf ha
  rw [lowered,LinearMap.smul_apply,LinearMap.comp_apply,
    B.locality j k _ (chart_compact hf) (chart_apart ha h),smul_zero]

theorem lowered_conserve (B : RaisedStress Y K) : Hook.Conserved (lowered B) := by
  intro j f hf
  convert B.conserve j _ (chart_compact hf) using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change Hook.sg k • B.T j k (toChartTest (Hook.sg k • Hook.D k f)) = _
  rw [map_smul,map_smul,smul_smul,show Hook.sg k * Hook.sg k = 1 by
    unfold Hook.sg; split <;> norm_num,one_smul,chart_D]

#print axioms XuGap.NativeSchwartz.chart_support
#print axioms XuGap.NativeSchwartz.chart_apart
#print axioms XuGap.NativeSchwartz.lowered
#print axioms XuGap.NativeSchwartz.lowered_local
#print axioms XuGap.NativeSchwartz.lowered_conserve
end XuGap.NativeSchwartz
