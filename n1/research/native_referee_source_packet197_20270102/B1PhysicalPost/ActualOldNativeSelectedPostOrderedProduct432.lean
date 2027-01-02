import ActualOldNativeSelectedPostRoleCore432
import ActualOldPostWordKernel432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickGeneratedBase851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {G:Type}
variable [Fintype G][DecidableEq G]
variable (D SLog:PathMatrix G G)
local instance b1PostWordGraphKeyFintype:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance b1PostWordClosedKeyFintype:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance b1PostWordGraphKeyDecEq:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance b1PostWordClosedKeyDecEq:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable [LinearOrder (ActualOldNativeEndLabel432 G)]
local notation "Ext"=>ExteriorAlgebra ℂ (ActualOldNativeEndLabel432 G→₀ℂ)
local notation "scalar"=>actualOldNativePostScalar432 D SLog mult Bset Kset O
local notation "word"=>actualOldNativePostWordList432 D SLog mult Bset Kset O
local notation "basis"=>@signedBasis (ActualOldNativeEndLabel432 G) LinearOrder.toDecidableEq

def actualOldNativePostOccurrence432(h:ℝ)(d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ)(i:Key):Ext:=
  scalar h d s i • openProduct basis (word i)

theorem actualOldNativePostOrderedProduct432(h:ℝ)(d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ)(t:List Key):
    (t.map (actualOldNativePostOccurrence432 D SLog mult Bset Kset O h d s)).prod=
      (t.map (scalar h d s)).prod • openProduct basis (t.flatMap word):=by
  induction t with
  | nil=>simp [openProduct]
  | cons i t ih=>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,ih,actualOldNativePostOccurrence432]
    rw [actualOpenProductAppend432 (word i) (t.flatMap word)]
    exact smul_mul_smul_comm (scalar h d s i) (openProduct basis (word i)) (t.map (scalar h d s)).prod (openProduct basis (t.flatMap word))

theorem actualOldNativePostPrefixCoefficient432(h:ℝ)(d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ)
    (t:List Key)(v:Ext)(out:Finset (ActualOldNativeEndLabel432 G)):
    actualOutputCoefficient out ((t.map (actualOldNativePostOccurrence432 D SLog mult Bset Kset O h d s)).prod*v)=
      (t.map (scalar h d s)).prod * ∑src:Finset (ActualOldNativeEndLabel432 G),
        actualPostWordKernel432 (t.flatMap word) out src*actualOutputCoefficient src v:=by
  rw [actualOldNativePostOrderedProduct432,smul_mul_assoc,map_smul,actualPostWordKernelExact432,smul_eq_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePostOrderedProduct432
#print axioms Step17Source.Occupied.Marked.actualOldNativePostPrefixCoefficient432
