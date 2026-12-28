import D4Bridge.RateIdentify

/-! A common inverse-scale support controls both rows and the first
variation. The local tests may depend on the scale. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)
    (P : OriginalLocalPair S e (fun i => (he i).le)) {η : ℝ}

def InDiamonds (η : ℝ) : Prop :=
  ∀ i, ∃ f : SpaceTest, LocalTest (η/e i) f ∧ P.F i = (X.fields.smear a f).act ∧
    P.G i = (X.fields.smear (X.fields.conjugate a) (actualConjugateSpaceTest f)).act

theorem diamond_pair (d : ℝ) {f : SpaceTest} (hf : LocalTest η f)
    (front : ∀ i, P.F i = (X.fields.smear a (rateTest (he i) d f)).act)
    (back : ∀ i, P.G i = (X.fields.smear a (rateTest (he i) d f)).back) :
    InDiamonds X a e he P η := by
  intro i
  have hl := rate_local (he i) d hf
  exact ⟨_,hl,front i,(back i).trans (actualContinuumSmear_adjoint X a _ _
    (compact_of_local hl) (compact_of_local (dual_test hl))
    (actualConjugateSpaceTest_apply _)).symm⟩

theorem diamond_parity (hp : InDiamonds X a e he P η) :
    let A := P.act U S e (fun i => (he i).le) he
    let B := P.back U S e (fun i => (he i).le) he
    ((actualNativeGrading X e he U).core * A = if X.fields.parity a then -(A * (actualNativeGrading X e he U).core) else A * (actualNativeGrading X e he U).core) ∧
    ((actualNativeGrading X e he U).core * B = if X.fields.parity a then -(B * (actualNativeGrading X e he U).core) else B * (actualNativeGrading X e he U).core) := by
  constructor
  · refine row_parity X e U he P.F ⟨⟨P.hF,P.hFt⟩,P.p,P.hB⟩ _ ?_
    intro i
    obtain ⟨f,_,h,_⟩ := hp i
    rw [h]
    exact original_parity X a f
  · refine row_parity X e U he P.G ⟨⟨P.hG,P.hGt⟩,P.q,P.hD⟩ _ ?_
    intro i
    obtain ⟨f,_,_,h⟩ := hp i
    rw [h]
    simpa only [X.fields.same] using original_parity X (X.fields.conjugate a)
      (actualConjugateSpaceTest f)

theorem diamond_rows (hp : InDiamonds X a e he P η) (w : WardLocality X.fields) (z : ℂ) (i : ℕ) (y : Momentum) :
    let O := closedBall ((e i)⁻¹ • y) (η / e i)
    let A := S.shiftCore ((e i)⁻¹ • y) (P.F i)
    let B := S.shiftCore ((e i)⁻¹ • y) (P.G i)
    A ∈ actualLocalLinearRow X.fields O (X.fields.parity a) ∧
    B ∈ actualLocalLinearRow X.fields O (X.fields.parity a) ∧
    gradedDiff (X.fields.susy.spin z) A (X.fields.parity a) ∈
      actualLocalLinearRow X.fields O (!X.fields.parity a) := by
  obtain ⟨f,hf,hA,hB⟩ := hp i
  have h₁ := local_smear X a hf ((e i)⁻¹ • y) w z
  dsimp only
  rw [hA,hB]
  refine ⟨h₁.1,?_,h₁.2⟩
  simpa only [X.fields.same] using
    (local_smear X (X.fields.conjugate a) (dual_test hf) ((e i)⁻¹ • y) w z).1

#print axioms XuGap.NativeSchwartz.InDiamonds
#print axioms XuGap.NativeSchwartz.diamond_pair
#print axioms XuGap.NativeSchwartz.diamond_parity
#print axioms XuGap.NativeSchwartz.diamond_rows
end XuGap.NativeSchwartz
