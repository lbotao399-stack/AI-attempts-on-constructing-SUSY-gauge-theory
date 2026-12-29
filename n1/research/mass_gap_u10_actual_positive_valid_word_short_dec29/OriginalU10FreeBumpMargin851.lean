import XuGap.ActualCommonRNFreeOddSlab
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
variable (b:ContDiffBump actualFreeOddCenter)
 (hb:tsupport (b.normed volume)⊆actualFreeOddHalfBall)
include hb in
/-- The actual positive free bump has a uniform strictly positive margin
to both slab walls t=0,1. This fixed margin precedes the lattice scale;
it is not a fitted support sequence. -/
theorem originalU10FreeBumpMargin851:
    ∃ δ:ℝ,0<δ ∧ ∀ x, b.normed volume x ≠ 0 → δ ≤ x 0 ∧ δ ≤ 1-x 0:=by
  let C:=tsupport (b.normed volume)
  let g:Momentum→ℝ:=fun x=>min (x 0) (1-x 0)
  have hC:IsCompact C:=b.hasCompactSupport_normed
  have hg:Continuous g:=by unfold g;fun_prop
  by_cases hn:C.Nonempty
  · obtain ⟨a,ha,hm⟩:=hC.exists_isMinOn hn hg.continuousOn
    have hh:=hb ha
    change 0<a 0∧‖a‖<1 at hh
    have ha1:a 0<1:=(le_abs_self _).trans_lt ((PiLp.norm_apply_le a 0).trans_lt hh.2)
    refine ⟨g a,?_ ,?_⟩
    · exact lt_min hh.1 (sub_pos.mpr ha1)
    · intro x hx
      have hxc:x∈C:=subset_tsupport _ hx
      exact ⟨(hm hxc).trans (min_le_left _ _),(hm hxc).trans (min_le_right _ _)⟩
  · refine ⟨1/2,by norm_num,?_⟩
    intro x hx
    exact False.elim (hn ⟨x,subset_tsupport _ hx⟩)
#print axioms originalU10FreeBumpMargin851
end
end XuGap.NativeSchwartz
