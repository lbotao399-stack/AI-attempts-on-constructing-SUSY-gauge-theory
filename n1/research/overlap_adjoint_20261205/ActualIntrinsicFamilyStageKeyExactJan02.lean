import ActualIntrinsicFamilyLiteralMultiplicityJan02
import ActualIntrinsicFamilyNativeOwnerRosterJan02

/-! Exact full stage physical key roster, reconstructed from actual
true mandatory raw owners, original prior/current selection and numbered
exponent prefixes. The immutable universe excludes optional none. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
noncomputable section
variable {Ex K O Seed L:Type*}
 [Fintype Ex][DecidableEq Ex][DecidableEq K][DecidableEq O]
 [Fintype Seed][DecidableEq Seed][DecidableEq L]
local notation "Key"=>Finset Seed⊕(K⊕(Option O⊕(Ex×ℕ)))
local notation "copy" e i=>(Sum.inr (Sum.inr (Sum.inr (e,i))):Key)
variable (cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
variable (family:Finset L)(keys:L→Finset Key)(owners:L→Finset (Finset Seed))
variable (hNativePrefix:∀l∈family,∀e,∃m:ℕ,∀i,copy e i∈keys l↔i<m)
variable (hRoster:∀l∈family,keys l⊆actualPhysicalCutoffRoster cut Kall Oall)
variable (hOwners:∀l∈family,∀o, (.inl o:Key)∈keys l↔o∈owners l)
local notation "G"=>actualIntrinsicFamilyGlobalKeysJan02 family keys
local notation "mult"=>actualIntrinsicFamilyGlobalMultiplicityJan02 family
  (fun l=>actualIntrinsicPhysicalMultiplicityJan02 (keys l))
local notation "Kset"=>actualIntrinsicFamilyGlobalKJan02 family keys
local notation "Oset"=>actualIntrinsicFamilyGlobalOptionalJan02 family keys

/-- Exact original structural global code membership after full physical
owner decoding. It includes zero-leg exponent roles, and never
introduces an optional-none gas occurrence. -/
theorem actualIntrinsicFamilyStageCodeMembershipJan02(k:Key):
    k∈G↔match k with
    | .inl o=>o∈family.biUnion owners
    | .inr (.inl q)=>q∈Kset
    | .inr (.inr (.inl none))=>False
    | .inr (.inr (.inl (some q)))=>q∈Oset
    | .inr (.inr (.inr (e,i)))=>i<mult e:=by
  classical
  rcases k with o|⟨q|⟨q|⟨e,i⟩⟩⟩
  · simp only [actualIntrinsicFamilyGlobalKeysJan02,Finset.mem_biUnion]
    exact exists_congr fun l=>and_congr_right fun hl=>hOwners l hl o
  · exact (actualIntrinsicFamilyGlobalKMemJan02 family keys q).symm
  · cases q with
    | none=>
      constructor
      · intro h
        have h0:=actualIntrinsicFamilyGlobalRosterSubsetJan02 cut Kall Oall family keys hRoster h
        simp [actualPhysicalCutoffRoster] at h0
      · exact False.elim
    | some q=>exact (actualIntrinsicFamilyGlobalOptionalMemJan02 family keys q).symm
  · exact actualIntrinsicFamilyGlobalCopyMemJan02 family keys
      (fun l=>actualIntrinsicPhysicalMultiplicityJan02 (keys l))
      (actualIntrinsicFamilyLiteralPrefixJan02 family keys hNativePrefix) e i

end
end Step17Source.Occupied.IntrinsicStageJan02
