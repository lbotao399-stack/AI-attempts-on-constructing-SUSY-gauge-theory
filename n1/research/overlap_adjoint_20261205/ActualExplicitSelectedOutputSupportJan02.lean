import ActualChartPostWickPerBasisEnvelope432
import ActualExplicitSelectedOutputCoefficientPartitionJan02
import ActualExplicitSelectedPostEvenProductJan02

/-! Output support is inherited exactly by the original
positive per-basis envelope, even if the actual physical
coefficient is evaluated independently after selecting the
target. This pays the actual farthest slot moment without
ambient basis cardinality. Source candidate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickGeneratedBase851
open XuGap.ActualRecordPathAssignments851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

/-- The exact original positive selected Wick output bound
has support only on the original selected open word. -/
theorem actualSelectedGeneratedEnvelopeOutsideSupportJan02
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)(S B:Finset Out)
    (hWord:∀i∈actualAssignedOpenWord432 target d,i∈S)
    (hB:¬B⊆S):
    actualGeneratedPerBasisEnvelope432 target wo wp h d B=0:=by
  obtain ⟨A,c,hA,hword⟩:=actualSelectedWordSupportedRayJan02
    (actualAssignedOpenWord432 target d) S hWord
  have hne:A≠B:=by intro he; exact hB (he ▸ hA)
  unfold actualGeneratedPerBasisEnvelope432
  rw [hword,map_smul]
  simp [actualOutputCoefficient,hne]

/-- The exact original positive exterior convolution cannot
create a slot outside the union of the two genuine input
support sets. Equal numerical coefficients do not alter
this structural statement. -/
theorem actualSelectedPositiveProductOutsideSupportJan02
    (F G:Finset Out→ℝ)(S T B:Finset Out)
    (hF:∀A,¬A⊆S→F A=0)(hG:∀A,¬A⊆T→G A=0)
    (hB:¬B⊆S∪T):
    actualOldPositiveExteriorBasisProduct432 F G B=0:=by
  classical
  unfold actualOldPositiveExteriorBasisProduct432
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro C _
  by_cases ha:A⊆S
  · by_cases hc:C⊆T
    · have hne:A∪C≠B:=by
        intro he
        apply hB
        rw [←he]
        exact Finset.union_subset_union ha hc
      rw [actualSelectedBasisProductOutsideUnionJan02 A C B hne,norm_zero,mul_zero]
    · simp [hG C hc]
  · simp [hF A ha]

/-- True selected post+Wick positive envelope only sees its
registered complete output support. In the actual compiler
hOpen is the canonical selected local assignment target
receipt, and hPost the literal concatenated D word support;
the actual supported SL/identity words are empty. -/
theorem actualSelectedPostWickEnvelopeOutsideSupportJan02
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (Q:ℝ)(gPrice:Finset Out→ℝ)
    (d:ActualSharedChartAssignment432 (O:=O)(P:=P))(S B:Finset Out)
    (hOpen:∀i∈actualAssignedOpenWord432 target d,i∈S)
    (hPost:∀A,¬A⊆S→gPrice A=0)
    (hB:¬B⊆S):
    actualChartPostWickPerBasisEnvelope432 target wo wp h Q gPrice d B=0:=by
  unfold actualChartPostWickPerBasisEnvelope432
  rw [actualSelectedPositiveProductOutsideSupportJan02 gPrice
    (actualGeneratedPerBasisEnvelope432 target wo wp h d) S S B hPost
    (fun A ha=>actualSelectedGeneratedEnvelopeOutsideSupportJan02 target wo wp h d S A hOpen ha)
    (by simpa using hB),mul_zero]

end

section Post
open Step17Source.Occupied.HardTwo OriginalActualCompletePathMatrix948
variable {G Chart:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:ActualHeldPathFamily Chart G G)
variable (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ)

/-- Every original single selected post-role positive basis
price has only its literal empty or two-output-slot support. -/
theorem actualSelectedPostRolePriceOutsideSupportJan02
    (k:ActualOldSelectedPostRole432 D SLog)(S B:Finset (EndLabel G))
    (hWord:∀x∈actualExplicitSelectedPostWordJan02 D SLog k,x∈S)(hB:¬B⊆S):
    actualOldSelectedPostRolePrice432 D SLog h dp sp k B=0:=by
  obtain ⟨A,c,hA,hw⟩:=actualSelectedWordSupportedRayJan02
    (actualExplicitSelectedPostWordJan02 D SLog k) S hWord
  have hne:A≠B:=by intro he; exact hB (he ▸ hA)
  have hz:actualOutputCoefficient B
      (openProduct (signedBasis (EndLabel G)) (actualExplicitSelectedPostWordJan02 D SLog k))=0:=by
    rw [hw,map_smul]
    simp [actualOutputCoefficient,hne]
  rcases k with _|⟨p|p⟩ <;>
    simp [actualOldSelectedPostRolePrice432,actualExplicitSelectedPostWordJan02,openProduct] at hz ⊢ <;>
      simp [hz]

/-- Original ordered selected post positive basis product
retains the full actual selected D endpoint support and
empty scalar/identity supports. No extra output modes. -/
theorem actualSelectedPostBasisPriceOutsideSupportJan02
    (ks:List (ActualOldSelectedPostRole432 D SLog))(S B:Finset (EndLabel G))
    (hWord:∀k∈ks,∀x∈actualExplicitSelectedPostWordJan02 D SLog k,x∈S)(hB:¬B⊆S):
    actualOldSelectedPostBasisPrice432 D SLog h dp sp ks B=0:=by
  induction ks generalizing B with
  | nil=>
    have hz:=actualSelectedPostRolePriceOutsideSupportJan02 D SLog h dp sp none S B
      (by simp [actualExplicitSelectedPostWordJan02]) hB
    exact hz
  | cons k ks ih=>
    unfold actualOldSelectedPostBasisPrice432
    exact actualSelectedPositiveProductOutsideSupportJan02 _ _ S S B
      (fun A ha=>actualSelectedPostRolePriceOutsideSupportJan02 D SLog h dp sp k S A
        (hWord k (by simp)) ha)
      (fun A ha=>ih A (fun u hu=>hWord u (by simp [hu])) ha)
      (by simpa using hB)

end Post
end Step17Source.Occupied.Marked
