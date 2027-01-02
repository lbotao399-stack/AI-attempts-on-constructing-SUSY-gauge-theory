import ActualChronologicalConnectedFullBank432
import ActualOldEmittedNextFinalFlagHistory432

/-! A source candidate for the literal missing-assigned-flag
zero of a previous restored K. Do not change the original
current K guard, final tests, original selected roster, or
per-q signed coefficient. The actual emitted q adapter and
the exact row/fit receipts remain separate. Native replay
pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
  XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section

section Restore
variable {Site Label Mark Out:Type*}
  [DecidableEq Site][Fintype Label][DecidableEq Label]
  [LinearOrder Mark][Fintype Mark][LinearOrder Out][Fintype Out]
local notation "Bank" => ExternalBank (ExtLabel:=Mark)(Out:=Out)
local notation "Activity" => ActualIntegratedFullActivity
  (Site:=Site)(ExtLabel:=Mark)(Out:=Out)

/-- The actual signed external product is bilinear, hence one
zero marked bank annihilates the whole ordered product. -/
theorem actualFullBankOrderedProdZeroJan02(odd:Mark→Bool)(xs:List Bank)
    (h:(fun _=>0)∈xs):
    actualFullBankOrderedProd odd xs=(fun _=>0):=by
  induction xs with
  | nil=>simp at h
  | cons a as ih=>
    rcases List.mem_cons.mp h with he|ht
    · subst a
      funext I
      simp [actualFullBankOrderedProd,actualEvaluatedExternalProduct]
    · have hz:=ih ht
      funext I
      simp [actualFullBankOrderedProd,hz,actualEvaluatedExternalProduct]

variable (Γ:Label→Activity)(F:Finset Label)

/-- The actual original selected flagged bank is one factor of
this literal restored product, independent of the count of
negative-log correction copies. -/
theorem actualFullRestoredPackingZeroLeafJan02 {H:ℕ}
    (odd:Mark→Bool)
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ)
    (l:Label)(hl:l∈actualSelectedFlaggedRoster (actualFullActivityShape Γ) F)
    (hz:(Γ l).value=0):
    actualFullRestoredPackingBank Γ F odd mult=(fun _=>0):=by
  classical
  let flagged:=((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.map
    (fun l=>(Γ l).bank))
  have hbank:(Γ l).bank=(fun _=>0):=by
    funext I
    simp [ActualIntegratedFullActivity.bank,hz]
  have hmem:(fun _=>0)∈flagged:=by
    apply List.mem_map.mpr
    exact ⟨l,Finset.mem_toList.mpr hl,hbank⟩
  have hAbs:∀tail:List Bank,
      actualFullBankOrderedProd odd (flagged++tail)=(fun _=>0):=
    fun tail=>actualFullBankOrderedProdZeroJan02 odd _
      (List.mem_append.mpr (Or.inl hmem))
  unfold actualFullRestoredPackingBank
  dsimp only
  simp [show ((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.map
    (fun l=>(Γ l).bank))=flagged from rfl,hAbs]

/-- If one assigned site is missing, some original constituent
test fails. guardZero is the previous complete activity's
literal final-output predicate (actualOldFinalOutputFlagGuard_zero432),
not an arbitrary new current guard. The emitted q adapter
provides the actual union-of-flagged-leaves witness. -/
theorem actualFullRestoredPackingMissingFlagZeroJan02 {H:ℕ}
    (odd:Mark→Bool)
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ)
    (Bad D:Finset Site)(d:Site)(hd:d∈D)(hmiss:d∉Bad)
    (hUnion:∀x∈D,∃l∈actualSelectedFlaggedRoster (actualFullActivityShape Γ) F,
      x∈(Γ l).D)
    (guardZero:∀l,Bad∩(Γ l).X≠(Γ l).D→(Γ l).value=0):
    actualFullRestoredPackingBank Γ F odd mult=(fun _=>0):=by
  obtain ⟨l,hl,hdl⟩:=hUnion d hd
  have hf:Bad∩(Γ l).X≠(Γ l).D:=by
    intro he
    exact hmiss (Finset.mem_inter.mp (he.symm ▸ hdl)).1
  exact actualFullRestoredPackingZeroLeafJan02 Γ F odd mult l hl (guardZero l hf)

end Restore

section GuardCap
variable {Site:Type*}[DecidableEq Site]
/-- On the original outside-good guard, all assigned flags
actually present is exactly the historical assigned branch.
The numerical current hard profile does not prove this; the
historical zero for a missing flag handles the other case. -/
theorem actualAssignedFlagBranchEqJan02(Bad X D:Finset Site)
    (hDX:D⊆X)(hout:∀d∈X\D,d∉Bad)(hinside:D⊆Bad):
    Bad∩X=D:=by
  ext d
  constructor
  · intro hd
    obtain ⟨hb,hx⟩:=Finset.mem_inter.mp hd
    by_contra hn
    exact hout d (Finset.mem_sdiff.mpr ⟨hx,hn⟩) hb
  · intro hd
    exact Finset.mem_inter.mpr ⟨hinside hd,hDX hd⟩

theorem actualGroupedFlaggedPriceOnOutsideGoodJan02
    (Bad X D:Finset Site)(c:ℂ)(C:ℝ)
    (hC:0≤C)(hDX:D⊆X)(hout:∀d∈X\D,d∉Bad)
    (hvalid:Bad∩X=D→‖c‖≤C)
    (hzero:∀d∈D,d∉Bad→c=0):
    ‖c‖≤C:=by
  by_cases hmiss:∃d∈D,d∉Bad
  · obtain ⟨d,hd,hbad⟩:=hmiss
    rw [hzero d hd hbad,norm_zero]
    exact hC
  · have hi:D⊆Bad:=by
      intro d hd
      by_contra hn
      exact hmiss ⟨d,hd,hn⟩
    exact hvalid (actualAssignedFlagBranchEqJan02 Bad X D hDX hout hi)
end GuardCap

section Group
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
variable {N:ℕ+}{Q E K Mark Read:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read))

/-- Complete signed grouped coefficient is zero when each
actual q emitted to this label is zero. The physical q adapter
uses the restore theorem above or the exact own-D reset term.
No q filtering by numerical nonzero. -/
theorem actualOldGroupedKZeroJan02(k:K)(I:Finset Mark)(B:Basis)
    (h:∀q∈P.keys,P.emission q=.inr k→P.raw q I B=0):
    actualOldEmittedRoleCoefficient432 P (.inr k) I B=0:=by
  unfold actualOldEmittedRoleCoefficient432
  have hz:∀q∈actualOldEmittedRoleKeys432 P (.inr k),P.raw q I B=0:=by
    intro q hq
    have hh: q∈P.keys ∧ P.emission q=.inr k:=by
      simpa [actualOldEmittedRoleKeys432] using hq
    exact h q hh.1 hh.2
  generalize actualOldEmittedRoleKeys432 P (.inr k)=keys at *
  induction keys with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.map_cons,List.sum_cons,hz q (by simp),zero_add]
    exact ih (fun u hu=>hz u (by simp [hu]))

end Group
end
end Step17Source.Occupied.Marked
