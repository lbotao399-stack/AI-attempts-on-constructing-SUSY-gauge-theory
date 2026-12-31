import ActualHeldPhysicalFieldMeasurable432
import ActualOldReverseHeldRawPredictorSource432
import ActualOldReverseRawPredictorLikelihoodMeasurable432

/-! Direct actual old Held.rawNative → actual Q and H1
Borel reentry. The physical matrix embedding is continuous
injective compact, so entrywise Borel actual finite field
implies native SU2 Borel. Same used completion, real
chart, no new conditional law. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualOldReverseRawTaggedPredictor432
open Set MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]

theorem actualNativeSU2FromEntriesMeasurable432 (u:Z→SU2)
    (he:∀i j:Fin 2,Measurable (fun z=>fundamental (u z) i j)):
    Measurable u:=by
  have hf:Continuous fundamental:=by
    unfold fundamental ActualSU2HaarU01.mat
    fun_prop
  have hi:Function.Injective fundamental:=ActualSU2HaarU01.mat_injective
  have hm:Measurable (fun z=>fundamental (u z)):=by
    exact measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (he i))
  apply measurable_of_isClosed
  intro C hc
  have hc':IsClosed (fundamental '' C):=
    (hc.isCompact.image hf).isClosed
  have hset:u ⁻¹' C=(fun z=>fundamental (u z)) ⁻¹' (fundamental '' C):=by
    ext z
    change u z∈C↔fundamental (u z)∈fundamental '' C
    constructor
    · intro h;exact ⟨u z,h,rfl⟩
    · rintro ⟨v,h,hv⟩
      rw [←hi hv]
      exact h
  rw [hset]
  exact hm hc'.measurableSet

variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "R" => ActualOldAllChannelInputRow432 N M
variable (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)

theorem actualOldHeldCompletionMeasurable432 (i:I):
    Measurable (fun z:A0.used→ℝ=>actualHeldCompletion A0.used z A0.unused i):=by
  classical
  by_cases hi:i∈A0.used
  · simpa [actualHeldCompletion,hi] using (measurable_pi_apply (⟨i,hi⟩:A0.used))
  · simpa [actualHeldCompletion,hi] using (measurable_const (α:=A0.used→ℝ) (a:=A0.unused i))

theorem actualOldHeldRawNativeMeasurable432:
    Measurable A0.rawNative:=by
  apply measurable_pi_lambda _;intro e
  apply actualNativeSU2FromEntriesMeasurable432
  intro i j
  unfold ActualOrdinaryHeldPhysicalCoordinates.rawNative
  exact actualHeldFundamentalEntry_measurable432 A0.w
    (fun _ : A0.used→ℝ=>A0.rows) (fun _ _=>measurable_const)
      (fun _=>measurable_const) (fun z=>actualHeldCompletion A0.used z A0.unused)
      (actualOldHeldCompletionMeasurable432 A0)
      (Real.sqrt A0.y)⁻¹ (fun _=>A0.Ubar) (fun _=>A0.UF) A0.frozen e i j
        (fun _ _ _=>measurable_const) (fun _ _ _=>measurable_const)

variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)
variable (hUnique:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)

include hUnique in
theorem actualOldReverseHeldTaggedRawQMeasurable432:
    Measurable (actualOldReverseHeldRawQ432 G A0 a b hδ):=
  (rawPredictorMeasurable432 G hUnique a b hδ).comp (actualOldHeldRawNativeMeasurable432 A0)

include hUnique in
theorem actualOldReverseHeldTaggedRawLikelihoodMeasurable432
    (l:ActualOldReverseLikelihoodKey432 M.val):
    Measurable (fun z:A0.used→ℝ=>actualOldReverseHeldRawLikelihood432 G A0 a b z l):=
  (rawReverseLikelihoodMeasurable432 G hUnique a b l).comp (actualOldHeldRawNativeMeasurable432 A0)

end
end Step17Source.Occupied.Marked
