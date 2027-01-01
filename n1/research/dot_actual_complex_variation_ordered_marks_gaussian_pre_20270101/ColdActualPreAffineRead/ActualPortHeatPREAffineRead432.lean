import ActualPortHeatSameSubsetRoster432
import ActualPortHeatAffineSubset432
import ActualPortAuxFullShear432
/-! Exact same subset thermal PRE integral. The only lifted block
is the lower-right actual J P_S; no contact or new source is
inserted. Finite weights and list multiplicities are unchanged. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
def actualPortHeatPRELift432(B:Op n):Op (n⊕n):=fromBlocks 0 0 0 B
theorem actualPortHeatPRELiftAdd432(A B:Op n):
    actualPortHeatPRELift432 (A+B)=actualPortHeatPRELift432 A+actualPortHeatPRELift432 B:=by
  simp [actualPortHeatPRELift432,fromBlocks_add]
theorem actualPortHeatPRELiftSmul432(c:ℂ)(A:Op n):
    actualPortHeatPRELift432 (c • A)=c • actualPortHeatPRELift432 A:=by
  ext i j
  cases i <;> cases j <;> simp [actualPortHeatPRELift432]
theorem actualPortHeatPRELiftListSum432(l:List (Op n)):
    actualPortHeatPRELift432 l.sum=(l.map actualPortHeatPRELift432).sum:=by
  induction l with
  | nil=>simp [actualPortHeatPRELift432,fromBlocks_zero]
  | cons e l ih=>simp [actualPortHeatPRELiftAdd432,ih]
theorem actualPortHeatPRELiftSubset432(l:List (ℂ×Op n)):
    actualPortHeatPairSubsetWords432 (l.map fun e=>(e.1,actualPortHeatPRELift432 e.2))=
      (actualPortHeatPairSubsetWords432 l).map fun e=>(e.1,actualPortHeatPRELift432 e.2):=by
  induction l with
  | nil=>simp [actualPortHeatPairSubsetWords432,actualPortHeatPRELift432,fromBlocks_zero]
  | cons e l ih=>
    simp only [List.map_cons,actualPortHeatPairSubsetWords432,List.map_append,List.map_map,Function.comp_def,ih]
    congr 1
    apply List.map_congr_left
    intro r hr
    simp [actualPortHeatPRELiftAdd432]

theorem actualPortHeatPRELiftSquare432(A:Op n)(hA:actualPortGrassForm432 A^2=0):
    actualPortGrassForm432 (actualPortHeatPRELift432 A)^2=0:=by
  unfold actualPortHeatPRELift432
  rw [actualPortAuxBlockForm432,actualPortAuxFormZero432,map_zero,zero_add,←map_pow,hA,map_zero]
theorem actualPortHeatPRELiftKernel432(C A B:Op n):
    actualPortAuxPreKernel432 C (A+B)=actualPortAuxPreKernel432 C A+actualPortHeatPRELift432 B:=by
  unfold actualPortAuxPreKernel432 actualPortHeatPRELift432
  rw [fromBlocks_add]
  congr 1 <;> abel

theorem actualPortHeatPREAffineRead432(C A:Op n)(l:List (ℂ×Op n))
    (ht:∀e∈l,1+e.1≠0)(hA:∀e∈l,actualPortGrassForm432 e.2^2=0)
    (O:actualPortGrass432 (n⊕n)):
    ((actualPortHeatPairSubsetWords432 l).map fun e=>e.1 *
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (A+e.2))*O)).sum=
      ((l.map fun e=>1+e.1).prod) *
        actualPortBerezinLight432 (actualPortGrassGaussian432
          (actualPortAuxPreKernel432 C (A+(l.map fun e=>(e.1/(1+e.1)) • e.2).sum))*O):=by
  let L:=l.map fun e=>(e.1,actualPortHeatPRELift432 e.2)
  have hs:∀e∈L,1+e.1≠0:=by
    intro e he;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he;exact ht p hp
  have hsq:∀e∈L,actualPortGrassForm432 e.2^2=0:=by
    intro e he;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
    exact actualPortHeatPRELiftSquare432 p.2 (hA p hp)
  have h:=actualPortHeatAffineSubset432 (actualPortAuxPreKernel432 C A) L hs hsq
  have hread:=congrArg (fun W:actualPortGrass432 (n⊕n)=>actualPortBerezinLight432 (W*O)) h
  rw [actualPortHeatPRELiftSubset432] at hread
  simp only [L,List.map_map,Function.comp_def] at hread
  try simp_rw [←actualPortHeatPRELiftSmul432] at hread
  try simp_rw [←actualPortHeatPRELiftListSum432] at hread
  try simp_rw [←actualPortHeatPRELiftKernel432] at hread
  have hm:∀l':List (ℂ×Op n),
      actualPortBerezinLight432 (((l'.map fun e=>e.1 • actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (A+e.2))).sum)*O)=
      (l'.map fun e=>e.1*actualPortBerezinLight432
        (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C (A+e.2))*O)).sum:=by
    intro l'
    induction l' with
    | nil=>simp
    | cons e l' ih=>
      simp only [List.map_cons,List.sum_cons,add_mul,map_add,smul_mul_assoc,map_smul,smul_eq_mul,ih]
  rw [hm,smul_mul_assoc,map_smul,smul_eq_mul] at hread
  have hlift:(l.map fun x=>actualPortHeatPRELift432 ((x.1/(1+x.1)) • x.2)).sum=
      actualPortHeatPRELift432 ((l.map fun x=>(x.1/(1+x.1)) • x.2).sum):=by
    rw [actualPortHeatPRELiftListSum432,List.map_map] <;> rfl
  rw [hlift,←actualPortHeatPRELiftKernel432] at hread
  exact hread
end
end Paper
#print axioms Paper.actualPortHeatPREAffineRead432
