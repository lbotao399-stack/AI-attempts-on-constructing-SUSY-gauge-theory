import OrderedIndex.Site
import OrderedIndex.Coefficients
import LatticeDag.Exchange

/-! Literal finite original physical factorAt branch expansion.
Every factor keeps its ordered numbered position; each gluino
chooses a true physical native slot, curvature has empty word.
The coefficient includes the exact polyAt physical spacing.
No charge statement of a full uncentered matrix slot. -/
noncomputable section
open LatticeGap LatticeCharacter LatticeDag.Exchange OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
namespace OrderedIndex
variable {n:ℕ}[NeZero n]

abbrev ActualOldRawFactorBranch432 (n:ℕ) := ℂ × List (Slot n)

def actualOldNativeSlotPhase432 (i:Slot n):ℂ:=spinPhase i.2.1

def actualOldPhysicalFactorBranches432 (a:ℝ)(U:Config n)(x:Site n)(p:Factor):
    List (ActualOldRawFactorBranch432 n):=
  let m:ℂ:=((a^(-(p.1.weight:ℝ)/2):ℝ):ℂ)
  match p with
  | (.curv ds ρ σ,c)=>[(m*(ds.foldr (colorDiff U)
      (fun y b=>(curvatureCoord U y ρ σ b:ℂ)) x c),[])]
  | (.gluino ds α,c)=>(Finset.univ:Finset (Slot n)).toList.map
      (fun j=>(m*spinDiffs U ds (x,α,c) j,[j]))

theorem actualOldPhysicalFactorBranchPhase432 (a:ℝ)(U:Config n)(x:Site n)(p:Factor)
    (b:ActualOldRawFactorBranch432 n)
    (hb:b∈actualOldPhysicalFactorBranches432 a U x p)(hn:b.1≠0):
    (b.2.map actualOldNativeSlotPhase432).prod=factorPhase p:=by
  classical
  obtain ⟨⟨ds,ρ,σ⟩ | ⟨ds,α⟩,c⟩:=p
  · simp [actualOldPhysicalFactorBranches432] at hb
    rw [hb]
    simp [factorPhase,letterPhase]
  · obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
    have hspin:((x,α,c):Slot n).2.1=j.2.1:=by
      by_contra h
      exact hn (by simp [actualOldPhysicalFactorBranches432,stencil_entry U ds _ _ h])
    simp [actualOldNativeSlotPhase432,factorPhase,letterPhase,hspin]

theorem actualOldPhysicalFactorBranchRead432 (a:ℝ)(U:Config n)(x:Site n)(p:Factor):
    polyAt a U x (FreeAlgebra.ι ℂ p)=
      ((actualOldPhysicalFactorBranches432 a U x p).map
        (fun b=>b.1 • mon b.2)).sum:=by
  classical
  rw [polyAt,FreeAlgebra.lift_ι_apply]
  obtain ⟨⟨ds,ρ,σ⟩ | ⟨ds,α⟩,c⟩:=p
  · simp [actualOldPhysicalFactorBranches432,factorAt,mon_nil,Algebra.algebraMap_eq_smul_one,smul_smul]
  · simp [actualOldPhysicalFactorBranches432,factorAt,row,mon_cons,mon_nil,
      ←Finset.sum_toList,Finset.smul_sum,smul_smul]

def actualOldPhysicalWordBranches432 (a:ℝ)(U:Config n)(x:Site n):
    List Factor→List (ActualOldRawFactorBranch432 n)
  | []=>[(1,[])]
  | p::ps=>(actualOldPhysicalFactorBranches432 a U x p).flatMap
      fun b=>(actualOldPhysicalWordBranches432 a U x ps).map
        fun d=>(b.1*d.1,b.2++d.2)

theorem actualOldPhysicalWordBranchPhase432 (a:ℝ)(U:Config n)(x:Site n)
    (w:List Factor)(b:ActualOldRawFactorBranch432 n)
    (hb:b∈actualOldPhysicalWordBranches432 a U x w)(hn:b.1≠0):
    (b.2.map actualOldNativeSlotPhase432).prod=weight w:=by
  induction w generalizing b with
  | nil=>simp [actualOldPhysicalWordBranches432] at hb;rw [hb];rfl
  | cons p ps ih=>
    obtain ⟨f,hf,h⟩:=List.mem_flatMap.mp hb
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp h
    have hfg:f.1≠0∧g.1≠0:=by
      exact ⟨fun he=>hn (by simp [he]),fun he=>hn (by simp [he])⟩
    simp [List.map_append,List.prod_append,weight,
      actualOldPhysicalFactorBranchPhase432 a U x p f hf hfg.1,ih g hg hfg.2]

end OrderedIndex
