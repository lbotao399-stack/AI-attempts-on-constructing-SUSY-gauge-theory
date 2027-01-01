import ActualChartGeneratedPerBasisEnvelope432

/-! Actual fixed derivative-decoration row prices for original
Regions old physical Wick assignment. Unstruck rows keep their
sharp actual relative price; struck sender/open rows can have
a larger fixed differentiated path envelope. Use the SAME
send/accept normalizer u on every slot, so it cancels on every
valid matching even with different local rows. No differentiated
accept, no extra pairing factorial. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualWickUniqueness851
  ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851
  ActualGeneratedPathRow851 ActualCanonicalOpenWord851 XuGap.MagneticGrid
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

/-- A true selected set of derivative occurrences has been placed
on its original sender/open paths before this positive sum.
wo and wp are the corresponding actual marked path envelopes.
One common send/accept artificial u, not separately chosen for
each derivative slot. -/
theorem actualGeneratedDerivativePerBasisMass432
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)
    (h u:ℝ)(hu:0<u)(r:Fin n→ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (hrow:∀i,(∑d:SlotChoice (O:=O) (P:=P) i,
      actualPathChoiceWeight (wo i) (wp i) h d*
        actualPathAux851 u (actualPathChoiceKey d))≤r i):
    (∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
      actualGeneratedPerBasisEnvelope432 target wo wp h d out)≤∏i,r i:=by
  classical
  let w:=fun i q=>actualPathChoiceWeight (wo i) (wp i) h q
  let dec:=fun (_:Fin n) q=>actualPathChoiceKey q
  let key:=Function.Embedding.refl (Fin n)
  have hn:∀i q,0≤w i q*actualPathAux851 u (dec i q):=by
    intro i q
    apply mul_nonneg (actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) q)
    unfold actualPathAux851
    split <;> positivity
  calc
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,actualValidPathBareWeight851 key dec w d:=by
      apply Finset.sum_le_sum
      intro d _
      unfold actualGeneratedPerBasisEnvelope432
      rw [←Finset.mul_sum]
      have h0:0≤actualValidPathBareWeight851 key dec w d:=by
        unfold actualValidPathBareWeight851
        split
        · exact Finset.prod_nonneg fun i _=>actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) (d i)
        · simp
      simpa [key,dec,w] using mul_le_mul_of_nonneg_left
        (actualCanonicalAllTargets (actualAssignedOpenWord432 target d)) h0
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,∏i,w i (d i)*actualPathAux851 u (dec i (d i)):=by
      apply Finset.sum_le_sum
      intro d _
      unfold actualValidPathBareWeight851
      by_cases hd:originalJoinedDecorationValid944 key
          (fun i=>actualChoiceDecoration851 (dec i (d i)))
      · rw [if_pos hd,Finset.prod_mul_distrib,
          actualMatchingAuxOnly851 key (fun i=>dec i (d i)) u hu.ne' hd,mul_one]
      · rw [if_neg hd]
        exact Finset.prod_nonneg fun i _=>hn i (d i)
    _=∏i,∑q,w i q*actualPathAux851 u (dec i q):=by
      rw [Fintype.prod_sum]
    _≤_:=Finset.prod_le_prod (fun i _=>Finset.sum_nonneg (fun q _=>hn i q))
      (fun i _=>hrow i)

/-- Literal varied marked O/C occurrence row sum. The original
fixed unstruck u=√b/h can still be used for every marked row. -/
theorem actualGeneratedDerivativeRow432
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)
    (h u:ℝ)(hh:0<h)(hu:0<u)
    (s b:Fin n→ℝ)
    (hO:∀i,∑q,wo i q≤s i)(hP:∀i,∑j,∑q,wp i j q≤b i)(i:Fin n):
    (∑d:SlotChoice (O:=O) (P:=P) i,
      actualPathChoiceWeight (wo i) (wp i) h d*
        actualPathAux851 u (actualPathChoiceKey d))≤
        s i+b i/(u*h^2)+u:=by
  rw [actualGeneratedPathPriceExact]
  have hd:0≤u*h^2:=mul_nonneg hu.le (sq_nonneg h)
  exact add_le_add_right (add_le_add (hO i) (div_le_div_of_nonneg_right (hP i) hd)) u

/-- Variable path-row derivative price on the actual full
per-output-basis assignment sum. -/
theorem actualGeneratedDerivativeRowMass432
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)
    (h u:ℝ)(hh:0<h)(hu:0<u)(s b:Fin n→ℝ)
    (ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (hO:∀i,∑q,wo i q≤s i)(hP:∀i,∑j,∑q,wp i j q≤b i):
    (∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
      actualGeneratedPerBasisEnvelope432 target wo wp h d out)≤
      ∏i,(s i+b i/(u*h^2)+u):=
  actualGeneratedDerivativePerBasisMass432 target wo wp h u hu _ ho hp
    (actualGeneratedDerivativeRow432 wo wp h u hh hu s b hO hP)

end
end XuGap.ActualWickGeneratedBase851
