/- Insert in direct master near actualExplicitMasterFirstTraceMemJan02,
after LocalRoles notation and first trace definitions. Requires
ActualAssignedOrdinalOrderJan02. Numbered role occurrence stays
original, including an empty first mark/basis. -/
local notation "RoleKeyAt" i=>actualOldPregraphIndexedRoleGasKey432
  DMn.shape SLMn.shape mult Bset Kset O globalOrder i

def actualExplicitMasterSelectedRoleOrdinalsJan02(σ:Signature):List (Fin GlobalRoles.length):=
  (List.finRange GlobalRoles.length).filter (fun i=>RoleKeyAt i∈σ.members)

def actualExplicitMasterFirstAtJan02(p:GB)(i:Fin GlobalRoles.length):ℕ×Bs×Finset Mark:=
  (i.val,(p.1.2.1.2.2.2.2 i).1,(p.1.2.2 i).1)

theorem actualExplicitMasterTracePriorRecordsAtJan02(p:GB)(k:Key):
    (actualExplicitGlobalOwnerTraceJan02 p k).prior=
      ((List.finRange GlobalRoles.length).filter (fun i=>RoleKeyAt i=k)).map
        (actualExplicitMasterFirstAtJan02 p):=by
  classical
  simp only [actualExplicitGlobalOwnerTraceJan02,actualExplicitMasterPriorFirstRecordsJan02,
    List.length_ofFn,dif_pos rfl,List.get_ofFn,Fin.cast_eq_self]
  have hk:∀i:Fin GlobalRoles.length,
      actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O k=
        some (GlobalRoles.get i) ↔ RoleKeyAt i=k:=by
    intro i
    constructor
    · intro hi
      exact (actualOldPregraphIndexedRoleGasKey_unique432 DMn.shape SLMn.shape
        mult Bset Kset O globalOrder i k hi).symm
    · intro hi
      rw [←hi]
      exact actualOldPregraphIndexedRoleGasKey_decode432 DMn.shape SLMn.shape
        mult Bset Kset O globalOrder i
  -- Literal map/filterMap identity with the same original ordinal.
  simp_rw [hk]
  generalize List.finRange GlobalRoles.length=l
  induction l with
  | nil=>rfl
  | cons i l ih=>
    by_cases hh:RoleKeyAt i=k <;>
      simp [hh,ih,actualExplicitMasterFirstAtJan02]

theorem actualExplicitMasterTraceFirstOrderedJan02(anchor:Key)(σ:Signature)(p:GB):
    actualExplicitMasterLocalFirstTraceJan02 anchor σ p=
      (actualExplicitMasterSelectedRoleOrdinalsJan02 σ).map (actualExplicitMasterFirstAtJan02 p):=by
  classical
  unfold actualExplicitMasterLocalFirstTraceJan02 actualExplicitLocalSourceProjectionJan02
  simp only [List.flatMap_map,Function.comp_def]
  simp_rw [actualExplicitMasterTracePriorRecordsAtJan02]
  have hN:(globalOrder.filter (fun k=>k∈σ.members)).Nodup:=hOrder.filter _
  have hh:=U07ActualAssignedOrdinal.gatheredFirstOrdered GlobalRoles.length
    (fun i=>RoleKeyAt i) (globalOrder.filter (fun k=>k∈σ.members))
    (actualExplicitMasterFirstAtJan02 p) (fun _=>rfl) hN
  simpa [U07ActualAssignedOrdinal.selectedOrdinals,actualExplicitMasterSelectedRoleOrdinalsJan02,hAll]
    using hh

theorem actualExplicitMasterTraceRoleOrderJan02(σ:Signature):
    LocalRoles σ=(actualExplicitMasterSelectedRoleOrdinalsJan02 σ).map GlobalRoles.get:=by
  classical
  let D:=actualOldComponentInheritedRole432 DMn.shape SLMn.shape mult Bset Kset O
  let q:=fun r=>decide (∃k∈σ.members,D k=some r)
  have hd:∀k r,D k=some r→decide(k∈σ.members)=q r:=by
    intro k r h
    dsimp only [q]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hk
      exact ⟨k,hk,h⟩
    · rintro ⟨l,hl,hr⟩
      have he:=actualOldComponentInheritedRole_injectiveSome432 DMn.shape SLMn.shape
        mult Bset Kset O k l r h hr
      simpa [he] using hl
  have h0:=U07ActualAssignedOrdinal.filterMapPhysicalSelected D
    (fun k=>decide(k∈σ.members)) q hd globalOrder
  have hlist:GlobalRoles=(List.finRange GlobalRoles.length).map GlobalRoles.get:=by
    rw [List.finRange,List.map_ofFn]
    exact (List.ofFn_get _).symm
  have hp:∀i:Fin GlobalRoles.length,q (GlobalRoles.get i)=decide(RoleKeyAt i∈σ.members):=by
    intro i
    exact (hd (RoleKeyAt i) (GlobalRoles.get i)
      (actualOldPregraphIndexedRoleGasKey_decode432 DMn.shape SLMn.shape
        mult Bset Kset O globalOrder i)).symm
  calc
    LocalRoles σ=GlobalRoles.filter q:=h0
    _=((List.finRange GlobalRoles.length).map GlobalRoles.get).filter q:=
      congrArg (List.filter q) hlist
    _=(actualExplicitMasterSelectedRoleOrdinalsJan02 σ).map GlobalRoles.get:=by
      rw [List.filter_map]
      simp [Function.comp_def,hp,actualExplicitMasterSelectedRoleOrdinalsJan02]

/-- A genuine selected role ordinal supplies its exact first tuple
inside that key, not a representative chosen by numeric value. -/
theorem actualExplicitMasterTraceFirstAtOwnerJan02(σ:Signature)(p:GB)
    (i:Fin GlobalRoles.length)(hi:i∈actualExplicitMasterSelectedRoleOrdinalsJan02 σ):
    RoleKeyAt i∈σ.members ∧
    actualExplicitMasterFirstAtJan02 p i∈(actualExplicitGlobalOwnerTraceJan02 p (RoleKeyAt i)).prior:=by
  have hk:RoleKeyAt i∈σ.members:=(List.mem_filter.mp hi).2
  refine ⟨hk,?_⟩
  rw [actualExplicitMasterTracePriorRecordsAtJan02]
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange.mpr i.isLt,by simp⟩,rfl⟩
