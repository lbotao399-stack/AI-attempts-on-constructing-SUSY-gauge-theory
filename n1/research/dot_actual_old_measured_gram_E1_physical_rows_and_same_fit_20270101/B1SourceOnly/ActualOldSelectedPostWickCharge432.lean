import ActualOldCanonicalExteriorCharge432
import ActualOldActualWickSignedCharge432
import Step05ActualSelectedPostWickNumericalDifference432

/-! Original actual selected graph word consists of one creator
and one remover; closed scalar has the empty word. Preserve
true original selected key, protected numerical scalar, and
ordered local post product. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {G:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank

theorem actualOldSelectedPostWickWordCharge432(i:Key):
    actualOldExteriorCharge432 actualOldSignedCharge432 0
      (actualPostWickWord432 D SLog mult Bset Kset O i):=by
  unfold actualPostWickWord432
  split
  · have h:∀i j,(signedBasis (EndLabel G) i) j≠0→actualOldSignedCharge432 j=actualOldSignedCharge432 i:=by
      intro i j hn
      have he:j=i:=by
        by_contra hn'
        exact hn (by simp [signedBasis,Finsupp.single_apply,hn',Ne.symm hn'])
      rw [he]
    simpa [actualOldSignedCharge432] using
      (actualOldOpenWordCharge432 actualOldSignedCharge432 actualOldSignedCharge432
        (signedBasis (EndLabel G)) h [_,_])
  · exact actualOldExteriorChargeOne432 actualOldSignedCharge432

theorem actualOldSelectedPostWickCharge432(h:ℝ)(i:Key):
    actualOldExteriorCharge432 actualOldSignedCharge432 0
      (actualSelectedPostWickOccurrence D SLog mult Bset Kset O h i):=by
  rw [actualPostWickShapeScalarExact432]
  exact actualOldExteriorChargeSmul432 actualOldSignedCharge432 0 _ _
    (actualOldSelectedPostWickWordCharge432 D SLog mult Bset Kset O i)

theorem actualOldPostChargeList432(l:List (GraphExt G))
    (h:∀F∈l,actualOldExteriorCharge432 actualOldSignedCharge432 0 F):
    actualOldExteriorCharge432 actualOldSignedCharge432 0 l.prod:=by
  induction l with
  | nil=>exact actualOldExteriorChargeOne432 actualOldSignedCharge432
  | cons F fs ih=>
    simpa only [List.prod_cons,zero_add] using
      actualOldExteriorChargeMul432 actualOldSignedCharge432 0 0 _ _
        (h F (by simp)) (ih fun p hp=>h p (by simp [hp]))

variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
theorem actualOldLocalPostWickCharge432(h:ℝ):
    actualOldExteriorCharge432 actualOldSignedCharge432 0
      (actualLocalPostWickProduct D SLog mult N M L cutN Bset Kset O read c h):=by
  unfold actualLocalPostWickProduct
  apply actualOldPostChargeList432
  intro F hF
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hF
  rw [←hi]
  exact actualOldSelectedPostWickCharge432 D SLog mult Bset Kset O h _

end
end Step17Source.Occupied.Marked
