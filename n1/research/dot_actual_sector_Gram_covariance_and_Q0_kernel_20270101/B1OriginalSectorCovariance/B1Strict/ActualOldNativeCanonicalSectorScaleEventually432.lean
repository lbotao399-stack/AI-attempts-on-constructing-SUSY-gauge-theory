import ActualOldNativeMacroScaleLimit432
import ActualOldNativeCanonicalSectorStageGeometry432

/-! Literal original very-large threshold A = gbar^(49/50) becomes
smaller than any fixed positive stage cutoff. Together with an actual
macro radius r tending to infinity this pays every fixed stage
geometric radius eventually. We do not assert the original schedule
itself without its actual definition. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
open scoped Topology
noncomputable section

theorem actualOldNativeCanonicalSectorScaleEventually432
    (A0 r0:ℝ)(hA0:0<A0)(r:ℝ→ℝ)(hr:Tendsto r (𝓝[>] (0:ℝ)) atTop):
    ∀ᶠ gbar:ℝ in 𝓝[>] 0,
      0≤gbar^((49:ℝ)/50) ∧gbar^((49:ℝ)/50)<A0 ∧r0≤r gbar:=by
  have hp:Tendsto (fun x:ℝ=>x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0):=by
    have hc:=Real.continuousAt_rpow_const (0:ℝ) ((49:ℝ)/50) (Or.inr (by norm_num))
    have he:((0:ℝ)^((49:ℝ)/50))=0:=Real.zero_rpow (by norm_num)
    have hc':=hc.tendsto
    rw [he] at hc'
    exact hc'.mono_left nhdsWithin_le_nhds
  have hs:∀ᶠ x:ℝ in 𝓝[>] 0,x^((49:ℝ)/50)<A0:=
    hp.eventually (eventually_lt_nhds hA0)
  have hl:∀ᶠ x:ℝ in 𝓝[>] 0,r0≤r x:=(tendsto_atTop.1 hr) r0
  filter_upwards [self_mem_nhdsWithin,hs,hl] with x hx hxs hxl
  exact ⟨Real.rpow_nonneg (le_of_lt hx) _,hxs,hxl⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSectorScaleEventually432
