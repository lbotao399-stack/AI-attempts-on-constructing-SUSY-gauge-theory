import Step05ActualFirstMIDRawTaggedLocalBoxPhysical432
import Step05ActualFirstHardMIDNativeTileChord432
import Step05ActualFirstRawTiledMIDBoxPrice432

/-! Actual first identity-channel (10.5), on its literal raw
physical fine field, true hard MID projection and actual first
soft tagged predictor. No other numerical old one-grid table.
All fields in both energy row Inputs are actual registered
hard-incoming soft and first compound rows. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
variable (N M:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "RF" => RegisteredFace (N*2).val
local notation "MF" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val

/-- Both arrays use the same literal physical W and Q. The MID
array is not a placeholder old bare matrix: its actual incoming
hard diagonal history is used in every registered row. -/
def actualFirstMIDRegisteredBoxInput432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Paper.GaugeField(N*2))(W:Config M.val)(Q:B→SU2)(R:ℕ):
    Input (n:=N.val)(m:=M.val)(F:=MF)(B:=B)(C:=C)(K:=RegisteredComplement M.val):=
  registeredOrdinaryInput actualHardTwoPoleSplit step (actualFirstSoftRowConstants hc sc) v
    (actualFirstRawMIDConfig432 N cutN U) (actualFirstRawMIDConfig432 N cutN Ubar) W Q (R/2)

theorem actualFirstIdentityRawTiledBoxTransfer432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Paper.GaugeField(N*2))(W:Config M.val)(Q:B→SU2)(R:ℕ)
    (K:ℕ)(k:ℝ)(hk:0≤k)(z:C×Fin 3)
    (hBox:let X:=actualFirstMIDRegisteredBoxInput432 N M cutN hc sc step v U Ubar W Q R
      chord (X.coarseGroup z.1)≤fineBoxValue X (actualOldRegisteredFineBox432 step.L K) k z+
        noiseBoxValue X actualOldCoarseBoundarySet432 z):
    let X:=registeredFirstInput N M hc sc step v cutF cutN
      (sourceConfig (N*2) cutF U) (sourceConfig (N*2) cutF Ubar) W Q R
    chord (X.coarseGroup z.1)≤
      fineBoxValue X (actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L K) k z+
      noiseBoxValue X actualOldCoarseBoundarySet432 z:=by
  classical
  intro X
  let Y:=actualFirstMIDRegisteredBoxInput432 N M cutN hc sc step v U Ubar W Q R
  have hc0:chord (X.coarseGroup z.1)=chord (Y.coarseGroup z.1):=rfl
  have hn:noiseBoxValue X actualOldCoarseBoundarySet432 z=
      noiseBoxValue Y actualOldCoarseBoundarySet432 z:=rfl
  have hf:fineBoxValue Y (actualOldRegisteredFineBox432 step.L K) k z≤
      fineBoxValue X (actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L K) k z:=by
    unfold fineBoxValue actualFirstRegisteredRawTiledBox432
    rw [Finset.sum_image (fun _ _ _ _ h=>actualFirstRawMIDTileInjective432 N cutF cutN h)]
    rw [Finset.sum_product]
    apply Finset.sum_le_sum
    intro p hp
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hk
    exact actualFirstRawMIDNativeTileChord432 N cutF cutN U p
  rw [hc0,hn]
  exact hBox.trans (add_le_add_right hf _)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstIdentityRawTiledBoxTransfer432
