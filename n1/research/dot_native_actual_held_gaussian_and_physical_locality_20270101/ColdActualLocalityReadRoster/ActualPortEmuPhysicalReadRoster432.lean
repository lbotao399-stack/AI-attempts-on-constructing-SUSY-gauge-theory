import ActualPortEmuDressedPhysicalLocality432
/-! Fixed finite roster of the exact physical plaquette vertices read
by an ordered local word. Every local physical site reads at most 16
four-step squares, each with five listed vertices; periodic duplicates
are allowed and only improve the cardinality bound. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 800000

def actualPortPhysicalLocalReadFinset432 {N:Side}(x:Site N):Finset (Site (More N)):=
  (Finset.univ:Finset (Fin 4×Fin 4)).biUnion fun p=>(visits (node x) (square p.1 p.2)).toFinset

def actualPortPhysicalWordReadFinset432 {N:Side}(w:List (Site N×ActualPortFieldLight432)):Finset (Site (More N)):=
  w.toFinset.biUnion fun a=>actualPortPhysicalLocalReadFinset432 a.1

theorem actualPortPhysicalLocalReadCard432 {N:Side}(x:Site N): (actualPortPhysicalLocalReadFinset432 x).card≤80:=by
  unfold actualPortPhysicalLocalReadFinset432
  calc
    _≤(Finset.univ:Finset (Fin 4×Fin 4)).card*5:=by
      apply Finset.card_biUnion_le_card_mul
      intro p hp
      exact (List.toFinset_card_le _).trans_eq (by rfl)
    _=_:=by norm_num [Fintype.card_prod]

theorem actualPortPhysicalWordReadCard432 {N:Side}(w:List (Site N×ActualPortFieldLight432)):
    (actualPortPhysicalWordReadFinset432 w).card≤80*w.length:=by
  unfold actualPortPhysicalWordReadFinset432
  calc
    _≤w.toFinset.card*80:=by
      apply Finset.card_biUnion_le_card_mul
      intro a ha
      exact actualPortPhysicalLocalReadCard432 a.1
    _≤w.length*80:=Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    _=_:=Nat.mul_comm ..

theorem actualPortPhysicalWordReadRegionFinset432 {N:Side}(w:List (Site N×ActualPortFieldLight432)):
    actualPortPhysicalWordReadRegion432 w=↑(actualPortPhysicalWordReadFinset432 w):=by
  ext y
  unfold actualPortPhysicalWordReadRegion432 actualPortPhysicalWordReadFinset432 actualPortPhysicalLocalReadFinset432
  simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_biUnion,List.mem_toFinset,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rho,sigma,hy⟩
    exact ⟨a,ha,(rho,sigma),hy⟩
  · rintro ⟨a,ha,p,hy⟩
    exact ⟨a,ha,p.1,p.2,hy⟩
end
end Paper
#print axioms Paper.actualPortPhysicalLocalReadCard432
#print axioms Paper.actualPortPhysicalWordReadCard432
#print axioms Paper.actualPortPhysicalWordReadRegionFinset432
