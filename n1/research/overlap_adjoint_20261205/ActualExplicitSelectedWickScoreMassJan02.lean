import ActualChartPostWickPerBasisEnvelope432

/-! Before summing local occurrence labels: exact fixed selected
Wick assignment output mass uses its own valid bare path
product. No factor for the number of canonical output bases. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualWickUniqueness851
  ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851
  ActualGeneratedPathRow851 ActualCanonicalOpenWord851 XuGap.MagneticGrid
open Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

def actualExplicitSelectedBarePriceJan02
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (d:∀i,SlotChoice (O:=O)(P:=P) i):ℝ:=
  actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
    (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d

theorem actualExplicitSelectedBarePriceNonnegJan02
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (d:∀i,SlotChoice (O:=O)(P:=P) i):
    0≤actualExplicitSelectedBarePriceJan02 wo wp h d:=by
  classical
  unfold actualExplicitSelectedBarePriceJan02 actualValidPathBareWeight851
  split
  · exact Finset.prod_nonneg fun i _=>actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) (d i)
  · norm_num

theorem actualExplicitSelectedWickOutputMassJan02
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (d:∀i,SlotChoice (O:=O)(P:=P) i):
    (∑out:Finset Out,actualGeneratedPerBasisEnvelope432 target wo wp h d out)≤
      actualExplicitSelectedBarePriceJan02 wo wp h d:=by
  unfold actualGeneratedPerBasisEnvelope432 actualExplicitSelectedBarePriceJan02
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (actualCanonicalAllTargets (actualAssignedOpenWord432 target d))
    (actualExplicitSelectedBarePriceNonnegJan02 wo wp h ho hp d)).trans_eq (mul_one _)

theorem actualExplicitSelectedPostWickMassJan02
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (Q:ℝ)(gPrice:Finset Out→ℝ)(hQ:0≤Q)(hG:∀B,0≤gPrice B)
    (d:ActualSharedChartAssignment432 (O:=O)(P:=P)):
    (∑out:Finset Out,actualChartPostWickPerBasisEnvelope432 target wo wp h Q gPrice d out)≤
      Q*(∑B:Finset Out,gPrice B)*actualExplicitSelectedBarePriceJan02 wo wp h d:=by
  unfold actualChartPostWickPerBasisEnvelope432
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (actualOldPositiveExteriorBasisProduct_mass432 _ _ hG
      (actualGeneratedPerBasisEnvelope_nonneg432 target wo wp h ho hp d)) hQ).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (actualExplicitSelectedWickOutputMassJan02 target wo wp h ho hp d)
        (Finset.sum_nonneg fun _ _=>hG _)) hQ)
end
end XuGap.ActualWickGeneratedBase851
