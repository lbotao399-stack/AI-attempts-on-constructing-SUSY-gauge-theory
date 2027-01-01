import ActualFirstRawMarkedRoster432

/-! Exact original numbered marker choice provenance before whole
centering. Forgetting origin grouping returns the literal wordTerms. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable {N:ℕ+}

def actualFirstRawOriginChoices432 :List (RawPhysicalMark N)→List (List (RawMarkedTerm N))
  | []=>[[]]
  | m::ms=>(markerTerms m).flatMap fun t=>
      (actualFirstRawOriginChoices432 ms).map (List.cons t)

def actualFirstRawOriginJoin432 :List (RawMarkedTerm N)→RawMarkedTerm N
  | []=>⟨fun _=>1,[]⟩
  | t::ts=>t.join (actualFirstRawOriginJoin432 ts)

theorem actualFirstRawOriginChoices_wordTerms432 (l:List (RawPhysicalMark N)):
    (actualFirstRawOriginChoices432 l).map actualFirstRawOriginJoin432=wordTerms l:=by
  induction l with
  | nil=>rfl
  | cons m ms ih=>
    simp only [actualFirstRawOriginChoices432,wordTerms,List.map_flatMap,List.map_map,
      Function.comp_def,actualFirstRawOriginJoin432]
    congr 1
    funext x
    rw [←ih,List.map_map]
    rfl

theorem actualFirstRawOriginChoices_exactLength432 (l:List (RawPhysicalMark N))
    (t:List (RawMarkedTerm N))(ht:t∈actualFirstRawOriginChoices432 l):
    t.length=l.length:=by
  induction l generalizing t with
  | nil=>
    have he:t=[]:=by simpa [actualFirstRawOriginChoices432] using ht
    simp [he]
  | cons m ms ih=>
    obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp (by simpa only
      [actualFirstRawOriginChoices432] using ht)
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
    simp [ih b hb]

theorem actualFirstRawOriginChoice_eval432 (l:List (RawPhysicalMark N))
    (U:Paper.GaugeField (N*2)):
    ((actualFirstRawOriginChoices432 l).map
      (fun t=>(actualFirstRawOriginJoin432 t).eval U)).sum=rawPhysicalWord N l U:=by
  rw [←wordTerms_eval]
  unfold rawTermSum
  rw [←actualFirstRawOriginChoices_wordTerms432,List.map_map]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawOriginChoices_wordTerms432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawOriginChoice_eval432
