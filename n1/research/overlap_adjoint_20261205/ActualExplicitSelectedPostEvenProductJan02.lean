import ActualOldSelectedGraphScalarBasisPrice432
import ActualExplicitSelectedRecordExteriorSignJan02

/-! Original selected post roles are central scalars times
a fixed empty or two-generator exterior word. This gives the
literal selected-list regrouping across the actual components,
without identifying arbitrary graph matrices or scalar banks. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo OriginalActualCompletePathMatrix948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualCanonicalOpenWord851
open scoped BigOperators
noncomputable section
variable {G Chart:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:ActualHeldPathFamily Chart G G)

def actualExplicitSelectedPostWordJan02(k:ActualOldSelectedPostRole432 D SLog):List (EndLabel G):=
  match k with
  | some (.inl r)=>[.inl r.1,.inr r.2.1]
  | _=>[]

def actualExplicitSelectedPostScalarJan02(h:ℝ)(z:Chart)
    (k:ActualOldSelectedPostRole432 D SLog):ℂ:=
  match k with
  | none=>1
  | some (.inl r)=>(h:ℂ)^2*(D.at z).coef r.1 r.2.1 r.2.2
  | some (.inr r)=>(SLog.at z).coef r.1 r.1 r.2

theorem actualExplicitSelectedPostWordScalarExactJan02(h:ℝ)(z:Chart)
    (k:ActualOldSelectedPostRole432 D SLog):
    actualOldSelectedPostRoleValue432 D SLog h z k=
      actualExplicitSelectedPostScalarJan02 D SLog h z k •
      openProduct (signedBasis (EndLabel G)) (actualExplicitSelectedPostWordJan02 D SLog k):=by
  rcases k with _|⟨r|r⟩ <;>
    simp [actualOldSelectedPostRoleValue432,actualExplicitSelectedPostScalarJan02,
      actualExplicitSelectedPostWordJan02,actualPostGraphWeightedOccurrence,
      actualClosedScalarOccurrence,openProduct,Algebra.algebraMap_eq_smul_one]

/-- A genuine selected D/SL/identity word commutes with ANY
unchanged surviving Wick word. No numerical value is tested. -/
theorem actualExplicitSelectedPostWordCommutesJan02
    (k:ActualOldSelectedPostRole432 D SLog)(w:List (EndLabel G)):
    openProduct (signedBasis (EndLabel G)) (actualExplicitSelectedPostWordJan02 D SLog k)*
      openProduct (signedBasis (EndLabel G)) w=
    openProduct (signedBasis (EndLabel G)) w*
      openProduct (signedBasis (EndLabel G)) (actualExplicitSelectedPostWordJan02 D SLog k):=by
  rw [←actualOpenProductAppendJan02,←actualOpenProductAppendJan02]
  rcases k with _|⟨r|r⟩
  · simp [actualExplicitSelectedPostWordJan02]
  · exact actualPairOpenCommutesJan02 _ _ _ _
  · simp [actualExplicitSelectedPostWordJan02]

theorem actualExplicitSelectedPostOccurrenceCommutesJan02(h:ℝ)(z:Chart)
    (k l:ActualOldSelectedPostRole432 D SLog):
    actualOldSelectedPostRoleValue432 D SLog h z k*
      actualOldSelectedPostRoleValue432 D SLog h z l=
    actualOldSelectedPostRoleValue432 D SLog h z l*
      actualOldSelectedPostRoleValue432 D SLog h z k:=by
  simp only [actualExplicitSelectedPostWordScalarExactJan02,smul_mul_smul_comm]
  rw [actualExplicitSelectedPostWordCommutesJan02 D SLog k,mul_comm]

/-- The original ordered post list splits by genuine member
fibers using a permutation of the original numbered positions.
Every repeated occurrence is retained; no choice of subset
of label TYPES substitutes for the numbered list. -/
theorem actualExplicitSelectedPostProductPermJan02(h:ℝ)(z:Chart)
    (a b:List (ActualOldSelectedPostRole432 D SLog))(hab:a.Perm b):
    (a.map (actualOldSelectedPostRoleValue432 D SLog h z)).prod=
      (b.map (actualOldSelectedPostRoleValue432 D SLog h z)).prod:=by
  induction hab with
  | nil=>rfl
  | cons k h ih=>simp [ih]
  | swap a b l=>
    simp only [List.map_cons,List.prod_cons,←mul_assoc]
    rw [actualExplicitSelectedPostOccurrenceCommutesJan02 D SLog h z]
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

/-- The actual ordered full post product is the scalar
product times the concatenated literal post words. -/
theorem actualExplicitSelectedPostProductWordsJan02(h:ℝ)(z:Chart)
    (a:List (ActualOldSelectedPostRole432 D SLog)):
    (a.map (actualOldSelectedPostRoleValue432 D SLog h z)).prod=
      (a.map (actualExplicitSelectedPostScalarJan02 D SLog h z)).prod •
      openProduct (signedBasis (EndLabel G)) (a.flatMap (actualExplicitSelectedPostWordJan02 D SLog)):=by
  induction a with
  | nil=>simp [openProduct]
  | cons k a ih=>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,
      actualExplicitSelectedPostWordScalarExactJan02,ih,actualOpenProductAppendJan02]
    exact smul_mul_smul_comm _ _ _ _
end
end Step17Source.Occupied.Marked
