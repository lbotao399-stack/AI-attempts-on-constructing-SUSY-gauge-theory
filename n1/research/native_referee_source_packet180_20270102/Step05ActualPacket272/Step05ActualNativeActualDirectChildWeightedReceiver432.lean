import Step05ActualNativeAnchoredLinkPrior432

/-! Exact chronological direct child at the literal original MeshRead
limits. Once the actual finite rooted arrays are registered and the
same physical mesh coefficients are Cauchy, no independent link-limit
or next history bank is selected. C4 uses the fresh literal C3 lift. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Topology
open Filter
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable (step:ActualOrdinaryHistoryStep)
local notation "Mesh"=>RawTopOriginalOrdinaryMesh432 (Patch:=Patch) (Order:=Order) (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) step

def rawTopNativeMeshC3AnchoredLimit432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(meshes:ℕ→Mesh)
    (old3:RawTopDirectC3Bank432)(i:Fin 4)(c:Fin 3)(q:Fin 2→RawTopNativeLiftedJetSlot432):ℝ:=
  limUnder atTop (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3
    (fun j=>(q j).1.1) (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c))

theorem rawTopNativeActualDirectC3WeightedReceiver432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (meshes:ℕ→Mesh)(old3:RawTopDirectC3Bank432)(ρ B:ℝ)(hρ:0<ρ)
    (F:Fin 4→Fin 3→∀n:ℕ,(Fin 2→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (hF:∀i c,∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin 2→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F i c n q|≤B)
    (hRead:∀i c (q:Fin 2→RawTopNativeLiftedJetSlot432),∀ᶠ n:ℕ in atTop,
      F i c n (rawTopNativePeriodizedNumberedLabels432 2 (n+1) q)=
      rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 (fun j=>(q j).1.1)
        (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c))
    (hC:∀z i c,CauchySeq (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c)):
    ∃u>0,rawTopActualC3PriorWeighted432
      (rawTopOriginalC3Lifted432 (fun z i c=>limUnder atTop (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c))) u:=by
  let K:=rawTopNativeMeshC3AnchoredLimit432 step steps row meshes old3
  have hLim(i c q):Tendsto (fun n=>F i c n (rawTopNativePeriodizedNumberedLabels432 2 (n+1) q)) atTop (𝓝 (K i c q)):=by
    apply (hC (fun j=>(q j).1.1) (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c)).tendsto_limUnder.congr' 
    exact (hRead i c q).mono (fun _ h=>h.symm)
  have h:=rawTopNativeAnchoredC3PriorWeighted432 ρ B hρ F K hF hLim
  have he:(fun (z:Fin 2→LiftVector)(i:Fin 3→Fin 4)(c:Fin 3→Fin 3)=>
      K (i 2) (c 2) (fun j=>((z j,i j.castSucc),c j.castSucc)))=
      (fun z i c=>limUnder atTop (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c)):=by
    funext z i c
    unfold K rawTopNativeMeshC3AnchoredLimit432
    have hi:Fin.snoc (fun j:Fin 2=>i j.castSucc) (i 2)=i:=by exact Fin.snoc_init_self i
    have hc:Fin.snoc (fun j:Fin 2=>c j.castSucc) (c 2)=c:=by exact Fin.snoc_init_self c
    simp only [hi,hc]
  dsimp only at h
  rw [he] at h
  exact h

def rawTopNativeMeshC4AnchoredLimit432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(meshes:ℕ→Mesh)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(i:Fin 4)(c:Fin 3)(q:Fin 3→RawTopNativeLiftedJetSlot432):ℝ:=
  limUnder atTop (fun n=>rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4
    (fun j=>(q j).1.1) (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c))

theorem rawTopNativeActualDirectC4WeightedReceiver432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (meshes:ℕ→Mesh)(old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(ρ B:ℝ)(hρ:0<ρ)
    (F:Fin 4→Fin 3→∀n:ℕ,(Fin 3→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (hF:∀i c,∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin 3→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F i c n q|≤B)
    (hRead:∀i c (q:Fin 3→RawTopNativeLiftedJetSlot432),∀ᶠ n:ℕ in atTop,
      F i c n (rawTopNativePeriodizedNumberedLabels432 3 (n+1) q)=
      rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4 (fun j=>(q j).1.1)
        (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c))
    (hC:∀z i c,CauchySeq (fun n=>rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4 z i c)):
    ∃u>0,rawTopActualC4PriorWeighted432
      (rawTopOriginalC4Lifted432 (fun z i c=>limUnder atTop (fun n=>rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4 z i c))) u:=by
  let K:=rawTopNativeMeshC4AnchoredLimit432 step steps row meshes old3 new3 old4
  have hLim(i c q):Tendsto (fun n=>F i c n (rawTopNativePeriodizedNumberedLabels432 3 (n+1) q)) atTop (𝓝 (K i c q)):=by
    apply (hC (fun j=>(q j).1.1) (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c)).tendsto_limUnder.congr'
    exact (hRead i c q).mono (fun _ h=>h.symm)
  have h:=rawTopNativeAnchoredC4PriorWeighted432 ρ B hρ F K hF hLim
  have he:(fun (z:Fin 3→LiftVector)(i:Fin 4→Fin 4)(c:Fin 4→Fin 3)=>
      K (i 3) (c 3) (fun j=>((z j,i j.castSucc),c j.castSucc)))=
      (fun z i c=>limUnder atTop (fun n=>rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4 z i c)):=by
    funext z i c
    unfold K rawTopNativeMeshC4AnchoredLimit432
    have hi:Fin.snoc (fun j:Fin 3=>i j.castSucc) (i 3)=i:=by exact Fin.snoc_init_self i
    have hc:Fin.snoc (fun j:Fin 3=>c j.castSucc) (c 3)=c:=by exact Fin.snoc_init_self c
    simp only [hi,hc]
  dsimp only at h
  rw [he] at h
  exact h
/-- Same original common chronological child, with C4 reading the
fresh actual C3 bank from the very same mesh sequence. -/
theorem rawTopNativeActualDirectChildWeightedReceiver432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (meshes:ℕ→Mesh)(old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(ρ B3 B4:ℝ)(hρ:0<ρ)
    (F3:Fin 4→Fin 3→∀n:ℕ,(Fin 2→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (F4:Fin 4→Fin 3→∀n:ℕ,(Fin 3→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (hF3:∀i c,∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin 2→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F3 i c n q|≤B3)
    (hF4:∀i c,∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin 3→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F4 i c n q|≤B4)
    (hRead3:∀i c (q:Fin 2→RawTopNativeLiftedJetSlot432),∀ᶠ n:ℕ in atTop,
      F3 i c n (rawTopNativePeriodizedNumberedLabels432 2 (n+1) q)=
      rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 (fun j=>(q j).1.1)
        (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c))
    (hC3:∀z i c,CauchySeq (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c))
    (hRead4:∀i c (q:Fin 3→RawTopNativeLiftedJetSlot432),∀ᶠ n:ℕ in atTop,
      F4 i c n (rawTopNativePeriodizedNumberedLabels432 3 (n+1) q)=
      rawTopOriginalC4MeshRead432 step steps row (meshes n) old3
        (rawTopOriginalDirectChild432 step steps row meshes old3 old4).1 old4 (fun j=>(q j).1.1)
        (Fin.snoc (fun j=>(q j).1.2) i) (Fin.snoc (fun j=>(q j).2) c))
    (hC4:∀z i c,CauchySeq (fun n=>rawTopOriginalC4MeshRead432 step steps row (meshes n) old3
      (rawTopOriginalDirectChild432 step steps row meshes old3 old4).1 old4 z i c)):
    ∃u3>0,∃u4>0,
      rawTopActualC3PriorWeighted432 (rawTopOriginalDirectChild432 step steps row meshes old3 old4).1 u3∧
      rawTopActualC4PriorWeighted432 (rawTopOriginalDirectChild432 step steps row meshes old3 old4).2 u4:=by
  obtain ⟨u3,hu3,h3⟩:=rawTopNativeActualDirectC3WeightedReceiver432 step steps row meshes old3 ρ B3 hρ F3 hF3 hRead3 hC3
  obtain ⟨u4,hu4,h4⟩:=rawTopNativeActualDirectC4WeightedReceiver432 step steps row meshes old3
    (rawTopOriginalDirectChild432 step steps row meshes old3 old4).1 old4 ρ B4 hρ F4 hF4 hRead4 hC4
  exact ⟨u3,hu3,u4,hu4,h3,h4⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualDirectC3WeightedReceiver432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualDirectC4WeightedReceiver432

#print axioms Step17Source.Occupied.Marked.rawTopNativeActualDirectChildWeightedReceiver432
