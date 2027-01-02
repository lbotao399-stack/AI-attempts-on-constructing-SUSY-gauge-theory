import ActualOriginalPerBasisLintCleanPortJan02
import Mathlib.Data.Finset.Sort
/-! Before summing local occurrence labels: exact fixed selected
Wick assignment output mass uses its own valid bare path
product. No factor for the number of canonical output bases. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualWickUniqueness851
  ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851
  ActualGeneratedPathRow851 ActualCanonicalOpenWord851 XuGap.MagneticGrid
open scoped BigOperators
set_option maxHeartbeats 2500000
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

def actualExplicitSelectedBarePriceJan02
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):ℝ:=
  actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
    (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d

omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualExplicitSelectedBarePriceNonnegJan02
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    0≤actualExplicitSelectedBarePriceJan02 wo wp h d:=by
  classical
  unfold actualExplicitSelectedBarePriceJan02 actualValidPathBareWeight851
  split
  · exact Finset.prod_nonneg fun i _=>actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) (d i)
  · norm_num

omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualExplicitSelectedWickOutputMassJan02
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    (∑out:Finset Out,actualGeneratedPerBasisEnvelope432 target wo wp h d out)≤
      actualExplicitSelectedBarePriceJan02 wo wp h d:=by
  unfold actualGeneratedPerBasisEnvelope432 actualExplicitSelectedBarePriceJan02
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (actualCanonicalAllTargets (actualAssignedOpenWord432 target d))
    (actualExplicitSelectedBarePriceNonnegJan02 wo wp h ho hp d)).trans_eq (mul_one _)

/-- Weighted mass of one actual original open word, including
fermionic collision zero. When nonzero, its canonical basis
has the exact original open-word length, not an ambient basis
cardinality exponent. -/
theorem actualExplicitCanonicalOpenWeightedMassJan02
    (ρ:ℝ)(hρ:0≤ρ)(word:List Out):
    (∑B:Finset Out,ρ^B.card*‖actualOutputCoefficient B (openProduct (signedBasis Out) word)‖)≤
      ρ^word.length:=by
  classical
  simp_rw [actualCanonicalCoefficient]
  cases hw:actualCanonicalOpen word with
  | none=>simp; positivity
  | some q=>
    rcases q with ⟨z,w⟩
    have hdata:=actualCanonicalOpenData word z w hw
    have hN:w.Nodup:=hdata.2.2.imp (fun h=>ne_of_lt h)
    have hcard:w.toFinset.card=word.length:=(List.toFinset_card_of_nodup hN).trans hdata.2.1.length_eq
    rw [Finset.sum_eq_single w.toFinset]
    · simp [hdata.1, hcard]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

/- One genuinely fixed selected Wick assignment on the
physical raw h=1 coefficient: weighted open output mass pays
ρ for every actual open occurrence, and none for an accepted
pair. The original paired numerical price remains unchanged. -/
omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualExplicitSelectedWickWeightedOutputMassJan02
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)
    (ρ:ℝ)(hρ:0≤ρ)(ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    (∑out:Finset Out,ρ^out.card*actualGeneratedPerBasisEnvelope432 target wo wp 1 d out)≤
      ρ^(actualAssignedOpenWord432 target d).length*actualExplicitSelectedBarePriceJan02 wo wp 1 d:=by
  let P0:=actualExplicitSelectedBarePriceJan02 wo wp 1 d
  have hsum:(∑out:Finset Out,ρ^out.card*actualGeneratedPerBasisEnvelope432 target wo wp 1 d out)=
      P0*(∑out:Finset Out,ρ^out.card*‖actualOutputCoefficient out
        (openProduct (signedBasis Out) (actualAssignedOpenWord432 target d))‖):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro out _
    unfold P0 actualExplicitSelectedBarePriceJan02 actualGeneratedPerBasisEnvelope432
    ring
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left
    (actualExplicitCanonicalOpenWeightedMassJan02 ρ hρ (actualAssignedOpenWord432 target d))
    (actualExplicitSelectedBarePriceNonnegJan02 wo wp 1 ho hp d)).trans_eq (mul_comm _ _)


/-- Genuine canonical basis product from the original sorted
physical open words. Collision gives zero; otherwise pay the
two actual input degrees, not the ambient target count. -/
theorem actualExplicitSelectedBasisWeightedProductJan02(ρ:ℝ)(hρ:0≤ρ)
    (A B:Finset Out):
    (∑out:Finset Out,ρ^out.card*
      ‖actualOutputCoefficient out (actualOutputBasis A*actualOutputBasis B)‖)≤
      ρ^A.card*ρ^B.card:=by
  classical
  have hA:actualOutputBasis (O:=Out) A=openProduct (signedBasis Out) (A.sort (·≤·)):=by
    simpa using actualSortedOpenBasis (A.sort (·≤·)) (Finset.sortedLT_sort A).pairwise
  have hB:actualOutputBasis (O:=Out) B=openProduct (signedBasis Out) (B.sort (·≤·)):=by
    simpa using actualSortedOpenBasis (B.sort (·≤·)) (Finset.sortedLT_sort B).pairwise
  rw [hA,hB]
  have hword:openProduct (signedBasis Out) (A.sort (·≤·))*openProduct (signedBasis Out) (B.sort (·≤·))=
      openProduct (signedBasis Out) ((A.sort (·≤·))++(B.sort (·≤·))):=by
    simp only [actualOpenProductList,List.map_append,List.prod_append]
  rw [hword]
  have h:=actualExplicitCanonicalOpenWeightedMassJan02 ρ hρ ((A.sort (·≤·))++(B.sort (·≤·)))
  simpa [List.length_append,pow_add] using h

/-- Literal original positive exterior basis product, written
directly on the compiled actual coefficient basis. -/
def actualExplicitSelectedPositivePostProductJan02
    (F G:Finset Out→ℝ)(B:Finset Out):ℝ:=
  ∑A:Finset Out,∑C:Finset Out,
    F A*G C*‖actualOutputCoefficient B (actualOutputBasis A*actualOutputBasis C)‖

theorem actualExplicitSelectedPositivePostWeightedMassJan02
    (ρ:ℝ)(hρ:0≤ρ)(F G:Finset Out→ℝ)(hF:∀A,0≤F A)(hG:∀C,0≤G C):
    (∑B:Finset Out,ρ^B.card*actualExplicitSelectedPositivePostProductJan02 F G B)≤
      (∑A:Finset Out,ρ^A.card*F A)*(∑C:Finset Out,ρ^C.card*G C):=by
  classical
  unfold actualExplicitSelectedPositivePostProductJan02
  calc
    _=∑A:Finset Out,∑C:Finset Out,F A*G C*
      (∑B:Finset Out,ρ^B.card*‖actualOutputCoefficient B (actualOutputBasis A*actualOutputBasis C)‖):=by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro B _
      ring
    _≤∑A:Finset Out,∑C:Finset Out,F A*G C*(ρ^A.card*ρ^C.card):=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro C _
      exact mul_le_mul_of_nonneg_left
        (actualExplicitSelectedBasisWeightedProductJan02 ρ hρ A C)
        (mul_nonneg (hF A) (hG C))
    _=_:=by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro C _
      ring

/- Same physical selected Wick assignment, actual h=1 numeric
coefficient, original basis-dependent post graph price. Exact
proof-only ρ weight, no refit and no output basis count. -/
omit [(i : Fin n) → Fintype (O i)] [(i j : Fin n) → Fintype (P i j)] in
theorem actualExplicitSelectedPostWickDirectWeightedMassJan02
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)
    (ρ:ℝ)(hρ:0≤ρ)(ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (Q:ℝ)(gPrice:Finset Out→ℝ)(hQ:0≤Q)(hG:∀B,0≤gPrice B)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    (∑out:Finset Out,ρ^out.card*(Q*actualExplicitSelectedPositivePostProductJan02 gPrice
      (actualGeneratedPerBasisEnvelope432 target wo wp 1 d) out))≤
      Q*(∑B:Finset Out,ρ^B.card*gPrice B)*
        (ρ^(actualAssignedOpenWord432 target d).length*actualExplicitSelectedBarePriceJan02 wo wp 1 d):=by
  let W:=actualGeneratedPerBasisEnvelope432 target wo wp 1 d
  have hsum:(∑out:Finset Out,ρ^out.card*(Q*actualExplicitSelectedPositivePostProductJan02 gPrice W out))=
      Q*(∑out:Finset Out,ρ^out.card*actualExplicitSelectedPositivePostProductJan02 gPrice W out):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro out _
    ring
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left
    (actualExplicitSelectedPositivePostWeightedMassJan02 ρ hρ _ _ hG
      (actualGeneratedPerBasisEnvelope_nonneg432 target wo wp 1 ho hp d)) hQ).trans
    (by rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (actualExplicitSelectedWickWeightedOutputMassJan02 target wo wp ρ hρ ho hp d)
            (Finset.sum_nonneg fun _ _=>mul_nonneg (pow_nonneg hρ _) (hG _))) hQ)

end
end XuGap.ActualWickGeneratedBase851

#print axioms XuGap.ActualWickGeneratedBase851.actualExplicitSelectedBarePriceNonnegJan02
#print axioms XuGap.ActualWickGeneratedBase851.actualExplicitSelectedWickOutputMassJan02
#print axioms XuGap.ActualWickGeneratedBase851.actualExplicitCanonicalOpenWeightedMassJan02
#print axioms XuGap.ActualWickGeneratedBase851.actualExplicitSelectedWickWeightedOutputMassJan02
#print axioms XuGap.ActualWickGeneratedBase851.actualExplicitSelectedBasisWeightedProductJan02
#print axioms XuGap.ActualWickGeneratedBase851.actualExplicitSelectedPositivePostWeightedMassJan02
#print axioms XuGap.ActualWickGeneratedBase851.actualExplicitSelectedPostWickDirectWeightedMassJan02
