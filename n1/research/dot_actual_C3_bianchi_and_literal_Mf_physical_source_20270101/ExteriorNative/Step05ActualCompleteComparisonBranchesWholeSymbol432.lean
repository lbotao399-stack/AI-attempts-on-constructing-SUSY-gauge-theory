import Step05ActualOriginalComparisonModeBranchSymbol432
import Mathlib.Algebra.BigOperators.Ring.List
noncomputable section
namespace XuGap.MagneticFock947
variable {n:ℕ}
def originalRawModeLetters944 (l:List (RawComparisonSlot944 n)) (i:Fin n):List Bool:=
  (l.filter (fun z=>z.1==i)).map Prod.snd

end XuGap.MagneticFock947
namespace Step17Source.Occupied.Marked
open CliffordAlgebra OriginalActualThreeListArgumentMatrices948 XuGap.ActualWickOrderedRecords851 XuGap.MagneticFock947 Step17Source.Occupied.HardTwo
variable {n:ℕ} {F:Type*}[DecidableEq F]
structure ComparisonOccurrence (n : ℕ) (Owner Read : Type*) where
  mode : Fin n
  creation : Bool
  origin : Owner
  reads : List Read

def branchJoin (a b : ComparisonBranch n) : ComparisonBranch n :=
  ⟨a.coeff*b.coeff,a.signedSlots++b.signedSlots⟩

def groupBranches (l : List (RawComparisonSlot944 n)) :
    List (Fin n) → List (ComparisonBranch n)
  | []=>[⟨1,[]⟩]
  | i::is=>
    (modeBranches i (originalRawOneModeNormal944 (originalRawModeLetters944 l i))).flatMap
      fun b=>(groupBranches l is).map (branchJoin b)

def completeComparisonBranches {Owner Read : Type*}
    (raw : List (ComparisonOccurrence n Owner Read)) :
    List (ComparisonBranch n) :=
  let l:=raw.map fun a=>(a.mode,a.creation)
  (groupBranches l (List.finRange n)).map fun b=>
    {b with coeff := groupedRawSign l (List.finRange n)*b.coeff}


theorem actualComparisonModeBranchJoinValue432 (e:Fin n≃F)(a b:ComparisonBranch n):
    actualComparisonModeBranchValue432 e (branchJoin a b)=
      actualComparisonModeBranchValue432 e a*actualComparisonModeBranchValue432 e b :=by
  simp [actualComparisonModeBranchValue432,branchJoin,actualComparisonExteriorModeWord432,
    actualExteriorVectorWord432,List.map_append,List.prod_append,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm a.coeff b.coeff]

theorem actualComparisonBranchJoinSum432 (e:Fin n≃F)(a b:List (ComparisonBranch n)):
    ((a.flatMap fun u=>b.map (branchJoin u)).map (actualComparisonModeBranchValue432 e)).sum =
      (a.map (actualComparisonModeBranchValue432 e)).sum *
        (b.map (actualComparisonModeBranchValue432 e)).sum :=by
  induction a with
  | nil=>simp
  | cons u a ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,
      List.sum_cons,add_mul,ih]
    congr 1
    simp only [Function.comp_def,actualComparisonModeBranchJoinValue432]
    exact List.sum_map_mul_left b (actualComparisonModeBranchValue432 e) (actualComparisonModeBranchValue432 e u)

theorem actualComparisonOriginalModeBranchesWhole432 (e:Fin n≃F)
    (l:List (RawComparisonSlot944 n))(i:Fin n):
    ((modeBranches i (originalRawOneModeNormal944 (originalRawModeLetters944 l i))).map
      (actualComparisonModeBranchValue432 e)).sum =
      actualComparisonCanonicalSymbol
        ((l.filter fun z=>z.1==i).map (actualComparisonSignedMode432 e)) :=by
  rw [actualComparisonOriginalModeBranchesSymbol432,←actualOriginalComparisonModeReduction432]
  unfold actualComparisonCanonicalSymbol
  congr 2
  unfold originalRawModeLetters944
  rw [List.map_map]
  apply List.map_congr_left
  intro z hz
  have h:z.1=i:=by simpa using (List.mem_filter.mp hz).2
  simp [Function.comp_def,actualOriginalComparisonModeSlot432,actualComparisonSignedMode432,h]

theorem actualComparisonGroupBranchesSymbol432 (e:Fin n≃F)
    (l:List (RawComparisonSlot944 n))(is:List (Fin n)):
    ((groupBranches l is).map (actualComparisonModeBranchValue432 e)).sum =
      (is.map fun i=>actualComparisonCanonicalSymbol
          ((l.filter fun z=>z.1==i).map (actualComparisonSignedMode432 e))).prod :=by
  induction is with
  | nil=>simp [groupBranches,actualComparisonModeBranchValue432,actualComparisonExteriorModeWord432,
      actualExteriorVectorWord432]
  | cons i is ih=>
    rw [groupBranches,actualComparisonBranchJoinSum432,actualComparisonOriginalModeBranchesWhole432,ih]
    rfl

theorem actualComparisonBranchScaleSum432 (e:Fin n≃F)(c:ℂ)(b:List (ComparisonBranch n)):
    ((b.map fun t=>{t with coeff:=c*t.coeff}).map (actualComparisonModeBranchValue432 e)).sum =
      c • (b.map (actualComparisonModeBranchValue432 e)).sum :=by
  induction b with
  | nil=>simp
  | cons t b ih=>
    simp only [List.map_cons,List.sum_cons,ih,smul_add]
    simp [actualComparisonModeBranchValue432,smul_smul]

theorem actualCompleteComparisonBranchesWholeSymbol432 (e:Fin n≃F)
    {Owner Read:Type*}(raw:List (ComparisonOccurrence n Owner Read)):
    ((completeComparisonBranches raw).map (actualComparisonModeBranchValue432 e)).sum =
      actualComparisonCanonicalSymbol
        ((raw.map fun a=>(a.mode,a.creation)).map (actualComparisonSignedMode432 e)) :=by
  unfold completeComparisonBranches
  rw [actualComparisonBranchScaleSum432,actualComparisonGroupBranchesSymbol432]
  symm
  apply actualComparisonLiteralWholeGroupedSymbol432
  · exact List.nodup_finRange n
  · intro z hz
    simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCompleteComparisonBranchesWholeSymbol432
