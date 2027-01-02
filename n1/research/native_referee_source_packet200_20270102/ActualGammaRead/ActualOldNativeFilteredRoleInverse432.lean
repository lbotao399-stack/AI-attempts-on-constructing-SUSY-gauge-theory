import ActualOldNativeInheritedRoleProjection432
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Key Role Region:Type}
def actualOldNativeFilteredRoleKey432 (decode:Key→Option Role)(keys:List Key)
    (i:Fin ((keys.filterMap decode).length)):Key:=
  Classical.choose (List.mem_filterMap.mp (List.get_mem (keys.filterMap decode) i))

theorem actualOldNativeFilteredRoleKeyMem432 (decode:Key→Option Role)(keys:List Key)
    (i:Fin ((keys.filterMap decode).length)):
    actualOldNativeFilteredRoleKey432 decode keys i∈keys:=
  (Classical.choose_spec (List.mem_filterMap.mp (List.get_mem (keys.filterMap decode) i))).1

theorem actualOldNativeFilteredRoleKeyDecode432 (decode:Key→Option Role)(keys:List Key)
    (i:Fin ((keys.filterMap decode).length)):
    decode (actualOldNativeFilteredRoleKey432 decode keys i)=some ((keys.filterMap decode).get i):=
  (Classical.choose_spec (List.mem_filterMap.mp (List.get_mem (keys.filterMap decode) i))).2

theorem actualOldNativeFilteredRoleKeyUnique432 (decode:Key→Option Role)(keys:List Key)
    (hinj:∀i j r,decode i=some r→decode j=some r→i=j)
    (i:Fin ((keys.filterMap decode).length))(k:Key)
    (hk:decode k=some ((keys.filterMap decode).get i)):
    k=actualOldNativeFilteredRoleKey432 decode keys i:=
  hinj _ _ _ hk (actualOldNativeFilteredRoleKeyDecode432 decode keys i)

def actualOldNativeFilteredProvenanceKey432 (decode:Key→Option Role)(keys:List Key)
    (regionKey:Region→Key):Fin ((keys.filterMap decode).length)⊕Region→Key
  | .inl i=>actualOldNativeFilteredRoleKey432 decode keys i
  | .inr r=>regionKey r

theorem actualOldNativeFilteredProvenanceKeyMem432 (decode:Key→Option Role)(keys:List Key)
    (regionKey:Region→Key)(hr:∀r,regionKey r∈keys)
    (o:Fin ((keys.filterMap decode).length)⊕Region):
    actualOldNativeFilteredProvenanceKey432 decode keys regionKey o∈keys:=by
  cases o with
  | inl i=>exact actualOldNativeFilteredRoleKeyMem432 decode keys i
  | inr r=>exact hr r
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFilteredRoleKeyMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFilteredRoleKeyDecode432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFilteredRoleKeyUnique432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFilteredProvenanceKeyMem432
