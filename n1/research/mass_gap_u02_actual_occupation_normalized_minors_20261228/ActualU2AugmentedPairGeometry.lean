import XuGap.ActualU2AugmentedReferenceAux
import XuGap.ActualU2ReferenceCovariance
namespace XuGap.ActualU2AugmentedPairGeometry
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2ExteriorCAR ActualU2PairedTopRecursion
open ActualU2OccupiedWedgeAnnihilation ActualU2CenteredDilationWords ActualU2AugmentedReferenceAux
variable {p q:ℕ}
def oldSlot (i:PairSlot p):PairSlot (p+q):=(Fin.castAdd q i.1,i.2)
def auxSlot (i:PairSlot q):PairSlot (p+q):=(Fin.natAdd p i.1,i.2)
def extendedPlus (plus:Fin p→Bool) (extra:Fin q→Bool):Fin (p+q)→Bool:=Fin.addCases plus extra
def oldEmbedding (p q:ℕ):PVec p→ₗ[ℂ]PVec (p+q) where
  toFun v i:=Fin.addCases (fun a=>v (a,i.2)) (fun _=>0) i.1
  map_add' u v:=by funext i; rcases i with ⟨a,b⟩; refine Fin.addCases ?_ ?_ a <;> simp
  map_smul' c v:=by funext i; rcases i with ⟨a,b⟩; refine Fin.addCases ?_ ?_ a <;> simp
def extraEmbedding (p q:ℕ):PVec q→ₗ[ℂ]PVec (p+q) where
  toFun v i:=Fin.addCases (fun _=>0) (fun a=>v (a,i.2)) i.1
  map_add' u v:=by funext i; rcases i with ⟨a,b⟩; refine Fin.addCases ?_ ?_ a <;> simp
  map_smul' c v:=by funext i; rcases i with ⟨a,b⟩; refine Fin.addCases ?_ ?_ a <;> simp
def extraSites (p q:ℕ):Finset (PairSlot (p+q)) := Finset.univ.filter (fun i : PairSlot (p+q) => p ≤ i.1.val)
def extraFilled (p q:ℕ) (extra:Fin q→Bool):List (PVec (p+q)×PVec (p+q)) :=
  ((List.ofFn fun a:Fin q=>a).filter extra).map (fun a=>
    (basisVec (auxSlot (p:=p) (a,0)),basisVec (auxSlot (p:=p) (a,1))))
def augmentedColumns (L:List (PVec p×PVec p)) (extra:Fin q→Bool):List (PVec (p+q)×PVec (p+q)) :=
  L.map (fun v=>(oldEmbedding p q v.1,oldEmbedding p q v.2))++extraFilled p q extra
theorem extraEmbedding_support (v:PVec q) (i:PairSlot (p+q)) (hi:i∉extraSites p q):
    extraEmbedding p q v i=0 := by
  rcases i with ⟨a,b⟩
  refine Fin.addCases ?_ ?_ a hi
  · intro c _
    simp [extraEmbedding]
  · intro c hc
    exact False.elim (hc (by simp [extraSites,Fin.natAdd]))
theorem extra_fill_span (plus:Fin p→Bool) (extra:Fin q→Bool) (L:List (PVec p×PVec p))
    (i:PairSlot (p+q)) (hi:i∈extraSites p q) (hp:extendedPlus plus extra i.1=true):
    basisVec (partner i)∈Submodule.span ℂ {u:PVec (p+q)|u∈flatPairs (augmentedColumns L extra)} := by
  rcases i with ⟨a,b⟩
  refine Fin.addCases ?_ ?_ a hi hp
  · intro a ha _
    have hh:a.val<p:=a.isLt
    have hp':p≤a.val:=by simpa [extraSites,Fin.castAdd] using ha
    omega
  · intro a _ ha
    apply Submodule.subset_span
    let v:(PVec (p+q)×PVec (p+q)) :=
      (basisVec (auxSlot (p:=p) (a,0)),basisVec (auxSlot (p:=p) (a,1)))
    have hv:v∈extraFilled p q extra := by
      apply List.mem_map.mpr
      refine ⟨a,?_,rfl⟩
      simpa [extendedPlus] using ha
    have haug:v∈augmentedColumns L extra := List.mem_append.mpr (Or.inr hv)
    apply List.mem_flatMap.mpr
    refine ⟨v,haug,?_⟩
    fin_cases b <;> simp [v,partner,auxSlot]
theorem extra_empty_coordinate (plus:Fin p→Bool) (extra:Fin q→Bool) (L:List (PVec p×PVec p))
    (i:PairSlot (p+q)) (hi:i∈extraSites p q) (hp:extendedPlus plus extra i.1=false):
    ∀ z∈augmentedColumns L extra,z.1 i=0∧z.2 i=0 := by
  rcases i with ⟨a,b⟩
  refine Fin.addCases ?_ ?_ a hi hp
  · intro a ha _
    have hh:a.val<p:=a.isLt
    have hp':p≤a.val:=by simpa [extraSites,Fin.castAdd] using ha
    omega
  · intro a _ ha z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h
      simp [oldEmbedding]
    · obtain ⟨c,hc,rfl⟩:=List.mem_map.mp h
      have hpc:extra c=true:=by simpa using hc
      have hpa:extra a=false:=by simpa [extendedPlus] using ha
      have hne:c≠a:=fun he=>by rw [he,hpa] at hpc; contradiction
      simp [basisVec,Pi.single_apply,auxSlot,hne,Ne.symm hne]
theorem actual_augmented_centered_dilation (plus:Fin p→Bool) (extra:Fin q→Bool)
    (K:List (PVec p×PVec p)) (L:List (PVec p×PVec q)) (a:ℂ):
    orderedXWord (extendedPlus plus extra) (L.map (fun v=>a • oldEmbedding p q v.1+extraEmbedding p q v.2))
      (pairWedge (augmentedColumns K extra))=
    a^L.length • orderedXWord (extendedPlus plus extra) (L.map (fun v=>oldEmbedding p q v.1))
      (pairWedge (augmentedColumns K extra)) := by
  let M:=L.map (fun v=>(oldEmbedding p q v.1,extraEmbedding p q v.2))
  have hh:=augmented_arbitrary_centered_rows (extendedPlus plus extra) (augmentedColumns K extra) (extraSites p q) M a
    (fun v hv i hi=>by obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hv; exact extraEmbedding_support w.2 i hi)
    (extra_fill_span plus extra K) (extra_empty_coordinate plus extra K)
  simpa [M,List.map_map,Function.comp_def] using hh
#print axioms extraEmbedding_support
#print axioms extra_fill_span
#print axioms extra_empty_coordinate
#print axioms actual_augmented_centered_dilation
end
end XuGap.ActualU2AugmentedPairGeometry
