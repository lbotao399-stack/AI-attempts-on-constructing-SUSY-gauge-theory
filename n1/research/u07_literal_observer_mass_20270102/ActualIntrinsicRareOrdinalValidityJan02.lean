import ActualIntrinsicPhysicalRareDecodeJan02

/-! Exact dependent rare-choice legality from the successful
correct original local decoder. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{F B C K:Type}
 [Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
local notation "Prefix"=>Σargs:List (Link N.val),Fin args.length
variable (active:Link N.val→Bool)
variable (hardRaw:Pr→Finset (Link N.val))

/-- Successful actual E local decode gives the exact dependent
global rare alternative legality. Original remote Bool and
ordinal are matched against the actual guard, not refit. -/
theorem actualIntrinsicERareOrdinalValidJan02
    (support:Finset (Site N.val))(hard int raw orbitRaw orbitInt:Finset (Link N.val))
    (remote:Bool)(kind:ActualOldOccupiedEVariant432)(args:List (Link N.val))
    (codeRemote:Bool)(ord:Option ℕ)
    (h:(actualIntrinsicPhysicalRareDecodeJan02 active hardRaw
      (.E support hard int remote kind raw orbitRaw orbitInt args) (some (codeRemote,ord)) none none).isSome):
    remote=codeRemote ∧ ∀i,ord=some i→remote=true∧i<args.length:=by
  classical
  cases remote <;> cases kind <;> cases codeRemote <;> cases ord <;>
    simp [actualIntrinsicPhysicalRareDecodeJan02,actualIntrinsicRarePrefixAtOrdinalJan02] at h ⊢
  all_goals first | exact h | split at h <;> simp_all

/-- Successful chosen actual default has one real finite
representative, not an identity when its argument list is
empty or malformed. This is precisely the original Fin
fiber of a selected global default. -/
theorem actualIntrinsicDefaultRareOrdinalValidJan02(p:Pr)(ord:Option ℕ)
    (h:(actualIntrinsicPhysicalRareDecodeJan02 active hardRaw .none none (some p) ord).isSome):
    ∃i:Fin (actualIntrinsicDefaultRareArgsJan02 active hardRaw p).length,ord=some i.val:=by
  classical
  cases ord with
  | none => simp [actualIntrinsicPhysicalRareDecodeJan02] at h
  | some i =>
    have hi:i<(actualIntrinsicDefaultRareArgsJan02 active hardRaw p).length:=by
      by_contra! hn
      simp [actualIntrinsicPhysicalRareDecodeJan02,actualIntrinsicRarePrefixAtOrdinalJan02,hn] at h
    exact ⟨⟨i,hi⟩,rfl⟩

end
end Step17Source.Occupied.Marked
