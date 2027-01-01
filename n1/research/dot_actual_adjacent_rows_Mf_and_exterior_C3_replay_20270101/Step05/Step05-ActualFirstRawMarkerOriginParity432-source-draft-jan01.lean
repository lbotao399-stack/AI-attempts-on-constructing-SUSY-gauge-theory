import Step05ActualFirstRawOriginChoiceProvenance432

/-! Actual raw origin choice retains the numbered marker relation
and exact physical parity of each literal raw term, before whole
changeForm. No arbitrary replacement raw mark list. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable {N:ℕ+}

def actualFirstRawMarkOdd432:RawPhysicalMark N→Bool
  | .strength ..=>true
  | .bilinear ..=>false

theorem actualFirstRawMarkerTermParity432 (m:RawPhysicalMark N)
    (t:RawMarkedTerm N)(ht:t∈markerTerms m):
    t.slots.length%2=if actualFirstRawMarkOdd432 m then 1 else 0:=by
  cases m with
  | strength x ρ σ α a=>
    have he:=List.mem_singleton.mp ht
    subst t
    rfl
  | bilinear x u=>
    rw [markerTerms,List.mem_cons] at ht
    rcases ht with rfl|ht
    · rfl
    · obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp ht
      obtain ⟨b,hb,hm'⟩:=List.mem_flatMap.mp hm
      obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hm'
      rfl

theorem actualFirstRawOriginChoiceForall432 (l:List (RawPhysicalMark N))
    (t:List (RawMarkedTerm N))(ht:t∈actualFirstRawOriginChoices432 l):
    List.Forall₂ (fun m a=>a∈markerTerms m) l t:=by
  induction l generalizing t with
  | nil=>
    have he:t=[]:=by simpa [actualFirstRawOriginChoices432] using ht
    subst t
    exact .nil
  | cons m l ih=>
    obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp (by simpa only
      [actualFirstRawOriginChoices432] using ht)
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hm
    exact .cons ha (ih r hr)

/-- Keep both original marker occurrence ordinal and the original
within-marker slot ordinal, so repeated numerical spin slots
remain distinct labeled positions before centering. -/
abbrev ActualFirstRawOriginSlot432 (N:ℕ+):=ℕ×ℕ×Paper.Component N

def actualFirstRawOriginSlots432 (k:ℕ):
    List (RawMarkedTerm N)→List (ActualFirstRawOriginSlot432 N)
  | []=>[]
  | t::ts=>(t.slots.zipIdx.map fun p=>(k,p.2,p.1))++
      actualFirstRawOriginSlots432 (k+1) ts

theorem actualFirstRawOriginSlotsForget432 (k:ℕ)(l:List (RawMarkedTerm N)):
    (actualFirstRawOriginSlots432 k l).map (fun z=>z.2.2)=
      (actualFirstRawOriginJoin432 l).slots:=by
  induction l generalizing k with
  | nil=>rfl
  | cons t l ih=>
    simp [actualFirstRawOriginSlots432,actualFirstRawOriginJoin432,RawMarkedTerm.join,
      List.map_append,List.map_map,Function.comp_def,ih,List.zipIdx_map_fst]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMarkerTermParity432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawOriginSlotsForget432
