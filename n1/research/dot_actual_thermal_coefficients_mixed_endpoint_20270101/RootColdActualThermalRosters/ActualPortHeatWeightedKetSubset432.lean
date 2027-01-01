import ActualPortHeatPairSubsetGaussian432
import ActualPortMarkedProjectedRank432
/-! Literal finite weighted pair ket expansion with subset matrices,
weights, and selected exterior products carried together. Distinguish
this ket expansion (products of homogeneous rank-two forms) from the
thermal Gaussian read expansion (Gaussians of the subset matrices). -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
abbrev ActualPortHeatKetTerm432(n:Type*)[Fintype n]:=ℂ×ℕ×Op n×actualPortGrass432 n
def actualPortHeatKetSubset432:List (ℂ×Op n)→List (ActualPortHeatKetTerm432 n)
  | []=>[(1,0,0,1)]
  | e::l=>actualPortHeatKetSubset432 l++
    (actualPortHeatKetSubset432 l).map fun b=>(e.1*b.1,b.2.1+1,e.2+b.2.2.1,
      actualPortGrassForm432 e.2*b.2.2.2)

theorem actualPortHeatWeightedKetSubset432(l:List (ℂ×Op n))
    (hA:∀e∈l,actualPortGrassForm432 e.2^2=0):
    actualPortGrassGaussian432 ((l.map fun e=>e.1 • e.2).sum)=
      ((actualPortHeatKetSubset432 l).map fun e=>e.1 • e.2.2.2).sum:=by
  induction l with
  | nil=>
    simp only [List.map_nil,List.sum_nil,actualPortHeatKetSubset432,List.map_cons,List.sum_cons,one_smul,add_zero]
    rw [actualPortHeatPairGaussianLinear432 (0:Op n) (by simp [actualPortGrassForm432])]
    simp [actualPortGrassForm432]
  | cons e l ih=>
    simp only [List.map_cons,List.sum_cons]
    rw [actualPortGrassGaussianAdd432]
    have hs:actualPortGrassForm432 (e.1 • e.2)^2=0:=by
      have hh:actualPortGrassForm432 e.2*actualPortGrassForm432 e.2=0:=by simpa [pow_two] using hA e (by simp)
      rw [actualPortHeatPairFormSmul432,pow_two,smul_mul_smul_comm,hh,smul_zero]
    rw [actualPortHeatPairGaussianLinear432 _ hs,actualPortHeatPairFormSmul432,
      ih (fun b hb=>hA b (by simp [hb]))]
    simp only [actualPortHeatKetSubset432,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    rw [add_mul,one_mul]
    congr 1
    have hh:=actualPortListMulMapSum432 (e.1 • actualPortGrassForm432 e.2)
      (fun b:ActualPortHeatKetTerm432 n=>b.1 • b.2.2.2) (actualPortHeatKetSubset432 l)
    simp only [smul_mul_smul_comm] at hh
    exact hh.symm

theorem actualPortHeatWeightedKetRosterFock432(l:List (ℂ×Op n))
    (hA:∀e∈l,actualPortGrassForm432 e.2^2=0):
    pairWave ((l.map fun e=>e.1 • e.2).sum)=
      ((actualPortHeatKetSubset432 l).map fun e=>e.1 • actualPortCreationVac432 e.2.2.2).sum:=by
  have h:=congrArg actualPortCreationVac432 (actualPortHeatWeightedKetSubset432 l hA)
  have hleft:actualPortCreationVac432 (actualPortGrassGaussian432 ((l.map fun e=>e.1 • e.2).sum))=pairWave ((l.map fun e=>e.1 • e.2).sum):=by
    change acts (actualPortCreationAlg432 (actualPortGrassGaussian432 ((l.map fun e=>e.1 • e.2).sum))) (vacuum n)=_
    exact actualPortCreationGaussian432 _
  rw [hleft,map_list_sum] at h
  simpa only [List.map_map,Function.comp_def,map_smul] using h

end
end Paper
#print axioms Paper.actualPortHeatWeightedKetSubset432
#print axioms Paper.actualPortHeatWeightedKetRosterFock432
