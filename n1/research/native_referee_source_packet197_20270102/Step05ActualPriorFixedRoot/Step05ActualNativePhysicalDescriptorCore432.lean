import Step05ActualNativeOriginalA0StationaryFormulaCore432
import Step05ActualNativePriorUnsignedCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]
abbrev RawTopNativePhysicalDescriptor432(n:ℕ):=Link n×Bool
local notation "Desc"=>RawTopNativePhysicalDescriptor432 n
def actualA0OriginalNativeSiteCoord432(x:Site n):Fin 4→ZMod n:=
  fun k=>ZMod.finEquiv n (coord x k)

theorem actualA0OriginalNativeCoordSite432(x:Fin 4→ZMod n):
    actualA0OriginalNativeSiteCoord432 (actualA0OriginalNativeSiteOfCoord432 x)=x:=by
  funext k
  fin_cases k <;> simp [actualA0OriginalNativeSiteCoord432,actualA0OriginalNativeSiteOfCoord432,coord]

theorem actualA0OriginalNativeSiteCoordInv432(x:Site n):
    actualA0OriginalNativeSiteOfCoord432 (actualA0OriginalNativeSiteCoord432 x)=x:=by
  rcases x with ⟨x0,x1,x2,x3⟩
  simp [actualA0OriginalNativeSiteCoord432,actualA0OriginalNativeSiteOfCoord432,coord]

theorem actualA0OriginalNativeStepCoord432(x:Site n)(s:Step)(k:Fin 4):
    actualA0OriginalNativeSiteCoord432 (stepEnd x s) k=
      actualA0OriginalNativeSiteCoord432 x k+(signedNet [s] k:ZMod n):=by
  rcases s with j|j <;> fin_cases j <;> fin_cases k <;>
    simp [actualA0OriginalNativeSiteCoord432,stepEnd,advance,retreat,coord,signedNet,List.count_cons,beq_iff_eq,map_add,map_sub,sub_eq_add_neg]

theorem actualA0OriginalNativeSignedEndCoord432(x:Site n)(p:List Step)(k:Fin 4):
    actualA0OriginalNativeSiteCoord432 (endSigned x p) k=
      actualA0OriginalNativeSiteCoord432 x k+(signedNet p k:ZMod n):=by
  induction p generalizing x with
  | nil=>simp [endSigned,signedNet]
  | cons s p ih=>
    change actualA0OriginalNativeSiteCoord432 (endSigned (stepEnd x s) p) k=_
    rw [ih,actualA0OriginalNativeStepCoord432]
    have he:signedNet (s::p) k=signedNet [s] k+signedNet p k:=
      signedNet_append [s] p k
    rw [he,Int.cast_add,add_assoc]

def rawTopNativeStepDescriptor432(x:Site n)(s:Step):Desc:=
  match s with
  | .inl j=>((x,j),true)
  | .inr j=>((retreat x j,j),false)

def rawTopNativePathDescriptors432(x:Site n):List Step→List Desc
  | []=>[]
  | s::p=>rawTopNativeStepDescriptor432 x s::rawTopNativePathDescriptors432 (stepEnd x s) p

def rawTopNativePhysicalPolarized432 {k:ℕ}(P:RawTopPhysicalPotential432 n→ℝ)(A:Fin k→RawTopPhysicalPotential432 n):ℝ:=
  (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*P (fun e c=>∑j∈S,A j e c))/(Nat.factorial k:ℝ)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCoordSite432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeStepCoord432
