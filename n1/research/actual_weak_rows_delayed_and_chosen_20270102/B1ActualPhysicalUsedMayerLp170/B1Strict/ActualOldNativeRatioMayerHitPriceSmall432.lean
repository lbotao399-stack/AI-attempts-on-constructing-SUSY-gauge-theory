import ActualOldNativeRatioMayerFiniteHit432
/-! Every original label has a genuine held endpoint; if the complete
endpoint hit mass is small, no individual label price can exceed it.
Repeated endpoints retained in actual count. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {G I:Type}[Fintype I][DecidableEq I]
variable [DecidableEq (RatioLabel G I)]
theorem actualOldNativeRatioPriceLeEndpointHit432(F:Finset (RatioLabel G I))(b:RatioLabel G I→ℝ)
    (hb:∀l∈F,0≤b l)(l:RatioLabel G I)(hl:l∈F):
    ∃i:I,b l≤actualOldNativeRatioEndpointHit432 F b i:=by
  have h:(ratioEndpoints l).length≥1:=by cases l <;> simp [ratioEndpoints]
  obtain ⟨i,hi⟩:=List.exists_mem_of_ne_nil (l:=ratioEndpoints l) (by intro hz;rw [hz] at h;contradiction)
  have hc:1≤((ratioEndpoints l).count i:ℝ):=by
    exact_mod_cast Nat.succ_le_of_lt (List.count_pos_iff.mpr hi)
  refine ⟨i,?_⟩
  calc
    _=b l*1:=by ring
    _≤b l*((ratioEndpoints l).count i:ℝ):=mul_le_mul_of_nonneg_left hc (hb l hl)
    _≤actualOldNativeRatioEndpointHit432 F b i:=by
      unfold actualOldNativeRatioEndpointHit432
      exact Finset.single_le_sum (f:=fun k=>b k*((ratioEndpoints k).count i:ℝ))
        (fun k hk=>mul_nonneg (hb k hk) (Nat.cast_nonneg _)) hl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPriceLeEndpointHit432
