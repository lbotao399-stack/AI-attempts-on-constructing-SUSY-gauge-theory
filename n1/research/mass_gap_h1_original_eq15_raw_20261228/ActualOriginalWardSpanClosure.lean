import XuGap.ActualOriginalLocalLinearWard
noncomputable section
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H} (Q F : Module.End ℂ D)

theorem actualGradedDiff_twice (p : Bool) :
    gradedDiff Q (gradedDiff Q F p) (!p)=oddDiff (Q*Q) F := by
  cases p
  · change Q*(Q*F-F*Q)+(Q*F-F*Q)*Q=(Q*Q)*F-F*(Q*Q)
    simp only [mul_sub,sub_mul,mul_assoc]
    abel
  · change Q*(Q*F+F*Q)-(Q*F+F*Q)*Q=(Q*Q)*F-F*(Q*Q)
    simp only [mul_add,add_mul,mul_assoc]
    abel

variable [CompleteSpace H] {ι : Type*} {R : UnitResolution H} (X : ContinuumFields R ι)
variable (O : Set Momentum) (Q₀ : Module.End ℂ R.smooth)

theorem actualLocalWard_span (p : Bool)
    (h : ∀ i:ι,∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→tsupport f⊆O → X.parity i=p →
       gradedDiff Q₀ (X.smear i f).act p∈actualLocalLinearRow X O (!p))
    {A : Module.End ℂ R.smooth} (hA : A∈actualLocalLinearRow X O p) :
    gradedDiff Q₀ A p∈actualLocalLinearRow X O (!p) := by
  have hadd (a b : Module.End ℂ R.smooth) : gradedDiff Q₀ (a+b) p=gradedDiff Q₀ a p+gradedDiff Q₀ b p := by
    cases p
    · change Q₀*(a+b)-(a+b)*Q₀=(Q₀*a-a*Q₀)+(Q₀*b-b*Q₀)
      simp only [mul_add,add_mul]
      abel
    · change Q₀*(a+b)+(a+b)*Q₀=(Q₀*a+a*Q₀)+(Q₀*b+b*Q₀)
      simp only [mul_add,add_mul]
      abel
  have hsmul (c:ℂ) (a : Module.End ℂ R.smooth) : gradedDiff Q₀ (c • a) p=c • gradedDiff Q₀ a p := by
    cases p
    · change Q₀*(c • a)-(c • a)*Q₀=c • (Q₀*a-a*Q₀)
      rw [mul_smul_comm,smul_mul_assoc,smul_sub]
    · change Q₀*(c • a)+(c • a)*Q₀=c • (Q₀*a+a*Q₀)
      rw [mul_smul_comm,smul_mul_assoc,smul_add]
  induction hA using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,f,hf,hs,hp,rfl⟩ := ha
    exact h i f hf hs hp
  | zero =>
    have he : gradedDiff Q₀ 0 p=0 := by cases p <;> simp [gradedDiff,oddDiff]
    rw [he]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [hadd]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [hsmul]
    exact Submodule.smul_mem _ c ha

theorem actualLocalWard_second (p : Bool)
    (h : ∀ q:Bool,∀ i:ι,∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→tsupport f⊆O → X.parity i=q →
      gradedDiff Q₀ (X.smear i f).act q∈actualLocalLinearRow X O (!q))
    {A : Module.End ℂ R.smooth} (hA : A∈actualLocalLinearRow X O p) :
    oddDiff (Q₀*Q₀) A∈actualLocalLinearRow X O p := by
  have h1 := actualLocalWard_span X O Q₀ p (h p) hA
  have h2 := actualLocalWard_span X O Q₀ (!p) (h (!p)) h1
  simpa only [actualGradedDiff_twice,Bool.not_not] using h2

#print axioms XuGap.actualGradedDiff_twice
#print axioms XuGap.actualLocalWard_span
#print axioms XuGap.actualLocalWard_second
end XuGap