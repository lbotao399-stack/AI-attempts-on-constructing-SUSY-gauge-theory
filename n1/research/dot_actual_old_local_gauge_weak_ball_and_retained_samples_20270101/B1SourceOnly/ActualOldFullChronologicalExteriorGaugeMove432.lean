import ActualOldFullExteriorGaugeMap432

/-! Actual original regular/flagged chronological output action.
The geometry and numbered marked-input roster of each source
are exactly unchanged. Only full actual exterior values are
transformed, including every repeated restore copy. No selected
coefficient gauge equality or numerical role draw. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {Site Label E Out:Type*}
  [DecidableEq Site][Fintype Label][DecidableEq Label]
  [Fintype E][LinearOrder E][Fintype Out][LinearOrder Out]
local notation "Act" => ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=E)(Out:=Out)
local notation "Bank" => ExternalBank (ExtLabel:=E)(Out:=Out)
variable (T:(Out→₀ℂ)→ₗ[ℂ](Out→₀ℂ))

def actualOldActivityExteriorMove432(a:Act):Act:=
  {a with value:=actualOldExteriorSlotAction432 T a.value}

theorem actualOldActivityExteriorMove_bank432(a:Act):
    (actualOldActivityExteriorMove432 T a).bank=
      actualOldExteriorBankAction432 T a.bank:=by
  funext I
  unfold ActualIntegratedFullActivity.bank actualOldExteriorBankAction432
    actualOldActivityExteriorMove432 ActualIntegratedFullActivity.labels
  split <;> simp

variable (Γ:Label→Act)
local notation "Moved" => fun l=>actualOldActivityExteriorMove432 T (Γ l)

theorem actualOldActivityExteriorMove_shape432:
    actualFullActivityShape Moved=actualFullActivityShape Γ:=rfl

theorem actualOldRegularBankExteriorMove432
    (odd:E→Bool){H:ℕ}(a:ActualFullRegularTuple Γ H):
    actualFullRegularTupleBank Moved odd a=
      actualOldExteriorBankAction432 T (actualFullRegularTupleBank Γ odd a):=by
  classical
  funext I
  unfold actualFullRegularTupleBank actualOldExteriorBankAction432
  split
  · simp
  · rw [map_smul]
    congr 1
    have h:=congrFun (actualOldExteriorBankAction_ordered432 T odd
      (List.ofFn fun i:Fin a.1.val=>(Γ (a.2 i).1).bank)) I
    simp only [actualOldExteriorBankAction432] at h
    rw [h]
    rw [List.map_ofFn]
    simp_rw [Function.comp_def,←actualOldActivityExteriorMove_bank432]

variable (F:Finset Label)

theorem actualOldCorrectionCopyExteriorMove432
    (odd:E→Bool){H:ℕ}(a:actualFullOmittedRegular Γ F (H:=H)):
    actualFullCorrectionCopy Moved F odd a=
      actualOldExteriorBankAction432 T (actualFullCorrectionCopy Γ F odd a):=by
  funext I
  unfold actualFullCorrectionCopy actualOldExteriorBankAction432
  rw [map_neg,actualOldRegularBankExteriorMove432]
  rfl

/-- Literal original selected flagged and correction lists have
unchanged index/multiplicity shape. Their complete values map
through the same actual exterior action, preserving m! and n!.
The original true registry equality is not inferred from value. -/
theorem actualOldRestoredBankExteriorMove432
    (odd:E→Bool){H:ℕ}(mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):
    actualFullRestoredPackingBank Moved F odd mult=
      actualOldExteriorBankAction432 T (actualFullRestoredPackingBank Γ F odd mult):=by
  classical
  funext I
  unfold actualFullRestoredPackingBank actualOldExteriorBankAction432
  simp only [map_smul]
  congr 1
  let flagged:=((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.map
    (fun l=>(Γ l).bank))
  let corrections:=List.ofFn fun i:Fin (Fintype.card (actualFullOmittedRegular Γ F (H:=H)))=>
    let a:actualFullOmittedRegular Γ F (H:=H):=(Fintype.equivFin _).symm i
    List.replicate (mult a) (actualFullCorrectionCopy Γ F odd a)
  have h:=congrFun (actualOldExteriorBankAction_ordered432 T odd
    (flagged++corrections.flatten)) I
  change _=actualOldExteriorSlotAction432 T
    (actualFullBankOrderedProd odd (flagged++corrections.flatten) I)
  simp only [actualOldExteriorBankAction432] at h
  rw [h]
  unfold flagged corrections
  simp only [List.map_append,List.map_map,List.map_flatten,List.map_ofFn,List.map_replicate]
  simp_rw [Function.comp_def,←actualOldActivityExteriorMove_bank432,←actualOldCorrectionCopyExteriorMove432]

end Step17Source.Occupied.Marked
