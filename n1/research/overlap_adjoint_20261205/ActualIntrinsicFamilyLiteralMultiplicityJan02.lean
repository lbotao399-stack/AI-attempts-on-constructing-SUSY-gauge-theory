import ActualIntrinsicCompatibleFamilyStageSelectionJan02

/-! Literal static local multiplicity from the immutable numbered
physical key subset. The actual header prefix proof identifies this
count with the original native selected multiplicity. Thus a reverse
family does not supply multiplicities independently of its rows. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
noncomputable section
variable {Ex K O Seed L:Type*}
 [Fintype Ex][DecidableEq Ex][DecidableEq K][DecidableEq O]
 [Fintype Seed][DecidableEq Seed][DecidableEq L]
local notation "Key"=>Finset Seed⊕(K⊕(Option O⊕(Ex×ℕ)))
local notation "copy" e i=>(Sum.inr (Sum.inr (Sum.inr (e,i))):Key)

def actualIntrinsicPhysicalCopyIndicesJan02(keys:Finset Key)(e:Ex):Finset ℕ:=
  (keys.toList.filterMap fun k=>match k with
    | .inr (.inr (.inr (a,i)))=>if a=e then some i else none
    | _=>none).toFinset

theorem actualIntrinsicPhysicalCopyIndicesMemJan02(keys:Finset Key)(e:Ex)(i:ℕ):
    i∈actualIntrinsicPhysicalCopyIndicesJan02 keys e↔copy e i∈keys:=by
  classical
  simp only [actualIntrinsicPhysicalCopyIndicesJan02,List.mem_toFinset,List.mem_filterMap,Finset.mem_toList]
  constructor
  · rintro ⟨q,hq,h⟩
    rcases q with q|⟨q|⟨q|⟨a,j⟩⟩⟩ <;> simp at h
    by_cases ha:a=e
    · subst a
      simp [ha] at h
      subst j
      exact hq
    · simp [ha] at h
  · intro h
    exact ⟨_,h,by simp⟩

def actualIntrinsicPhysicalMultiplicityJan02(keys:Finset Key)(e:Ex):ℕ:=
  (actualIntrinsicPhysicalCopyIndicesJan02 keys e).card

theorem actualIntrinsicPhysicalMultiplicityExactJan02(keys:Finset Key)(e:Ex)(m:ℕ)
    (h:∀i,copy e i∈keys↔i<m):
    actualIntrinsicPhysicalMultiplicityJan02 keys e=m:=by
  have he:actualIntrinsicPhysicalCopyIndicesJan02 keys e=Finset.range m:=by
    ext i
    rw [actualIntrinsicPhysicalCopyIndicesMemJan02,Finset.mem_range,h]
  simp [actualIntrinsicPhysicalMultiplicityJan02,he]

variable (cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
variable (family:Finset L)(keys:L→Finset Key)
variable (hNativePrefix:∀l∈family,∀e,∃m:ℕ,∀i,copy e i∈keys l↔i<m)
variable (hRoster:∀l∈family,keys l⊆actualPhysicalCutoffRoster cut Kall Oall)

/-- The actual physical native prefix, once proven from the successful
header, identifies the computed literal count. No numerical coefficient
or further selected exponent list enters this definition. -/
theorem actualIntrinsicFamilyLiteralPrefixJan02(l:L)(hl:l∈family)(e:Ex)(i:ℕ):
    copy e i∈keys l↔i<actualIntrinsicPhysicalMultiplicityJan02 (keys l) e:=by
  obtain ⟨m,hm⟩:=hNativePrefix l hl e
  rw [actualIntrinsicPhysicalMultiplicityExactJan02 (keys l) e m hm]
  exact hm i

def actualIntrinsicFamilyLiteralStageChoiceJan02:ActualStageChoice cut Kall Oall:=
  actualIntrinsicFamilyStageChoiceJan02 cut Kall Oall family keys
    (fun l=>actualIntrinsicPhysicalMultiplicityJan02 (keys l))
    (actualIntrinsicFamilyLiteralPrefixJan02 family keys hNativePrefix) hRoster

end
end Step17Source.Occupied.IntrinsicStageJan02
