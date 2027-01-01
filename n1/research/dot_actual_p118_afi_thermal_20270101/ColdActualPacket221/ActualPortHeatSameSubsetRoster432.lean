import ActualPortHeatPairProjectionOrthogonal432
import ActualPortHeatWeightedKetSubset432
/-! One literal selected-pair subset roster for BOTH heat ket and
affine Gaussian read; no independent choice or reordered/killed
multiplicity. Left/right projected pair matrices use the same
P_S. This is essential for exact normalized heat transfer. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1050000
variable {n:Type*}[Fintype n][LinearOrder n]

def actualPortHeatSameSubsetRoster432:List (ℂ×ActualPortHeatPair432 n)→List (ℂ×List (ActualPortHeatPair432 n))
  | []=>[(1,[])]
  | e::l=>actualPortHeatSameSubsetRoster432 l++
    (actualPortHeatSameSubsetRoster432 l).map fun r=>(e.1*r.1,e.2::r.2)

def actualPortHeatPairKetProduct432(J:Op n)(l:List (ActualPortHeatPair432 n)):actualPortGrass432 n:=
  (l.map fun p=>actualPortGrassForm432 (actualPortHeatPairP432 p*J)).prod

theorem actualPortHeatSameSubsetKet432(J:Op n)(l:List (ℂ×ActualPortHeatPair432 n)):
    actualPortHeatKetSubset432 (l.map fun e=>(e.1,actualPortHeatPairP432 e.2*J))=
      (actualPortHeatSameSubsetRoster432 l).map fun r=>
        (r.1,r.2.length,actualPortHeatPairsProjection432 r.2*J,actualPortHeatPairKetProduct432 J r.2):=by
  induction l with
  | nil=>simp [actualPortHeatKetSubset432,actualPortHeatSameSubsetRoster432,
      actualPortHeatPairsProjection432,actualPortHeatPairKetProduct432]
  | cons e l ih=>
    simp only [List.map_cons,actualPortHeatKetSubset432,actualPortHeatSameSubsetRoster432,
      List.map_append,List.map_map,Function.comp_def,ih]
    congr 1
    apply List.map_congr_left
    intro r hr
    simp [actualPortHeatPairsProjection432,actualPortHeatPairKetProduct432,add_mul]

theorem actualPortHeatSameSubsetRead432(J:Op n)(l:List (ℂ×ActualPortHeatPair432 n)):
    actualPortHeatPairSubsetWords432 (l.map fun e=>(e.1,J*actualPortHeatPairP432 e.2))=
      (actualPortHeatSameSubsetRoster432 l).map fun r=>
        (r.1,J*actualPortHeatPairsProjection432 r.2):=by
  induction l with
  | nil=>simp [actualPortHeatPairSubsetWords432,actualPortHeatSameSubsetRoster432,
      actualPortHeatPairsProjection432]
  | cons e l ih=>
    simp only [List.map_cons,actualPortHeatPairSubsetWords432,actualPortHeatSameSubsetRoster432,
      List.map_append,List.map_map,Function.comp_def,ih]
    congr 1
    apply List.map_congr_left
    intro r hr
    simp [actualPortHeatPairsProjection432,mul_add]

theorem actualPortHeatSameSubsetSublist432(l:List (ℂ×ActualPortHeatPair432 n)):
    ∀r∈actualPortHeatSameSubsetRoster432 l,r.2.Sublist (l.map Prod.snd):=by
  induction l with
  | nil=>
    intro r hr
    simp only [actualPortHeatSameSubsetRoster432,List.mem_singleton] at hr
    subst r
    exact List.Sublist.slnil
  | cons e l ih=>
    intro r hr
    simp only [actualPortHeatSameSubsetRoster432,List.mem_append,List.mem_map] at hr
    rcases hr with h|⟨q,hq,rfl⟩
    · exact (ih r h).cons _
    · exact (ih q hq).cons₂ _
end
end Paper
#print axioms Paper.actualPortHeatSameSubsetKet432
#print axioms Paper.actualPortHeatSameSubsetRead432
#print axioms Paper.actualPortHeatSameSubsetSublist432
