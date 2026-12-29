import XuGap.ActualCommonRNPrimitiveLinear
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)

theorem actualGramFiber_ext_basis:
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    ∀ u v:actualGramFiber G hH hP,
      (∀ i,⟪actualGramFiberBasis G hH hP i,u⟫_ℂ=⟪actualGramFiberBasis G hH hP i,v⟫_ℂ)→u=v:=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  intro u v hu
  apply ext_inner_left ℂ
  intro z
  refine (actualGramFiber_dense G hH hP).induction_on z (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro a
  rw [←actualGramFiberWordLinear_apply]
  induction a using Finsupp.induction_linear with
  | zero=>simp
  | add a b ha hb=>simp only [map_add,inner_add_left,ha,hb]
  | single i c=>
    rw [←Finsupp.smul_single_one,map_smul,inner_smul_left,inner_smul_left]
    exact congrArg (fun z:ℂ=>conj c*z) (hu i)

variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (w:ℕ→H)

include hDense hGround hTrans in
/-- Every exact original countable roster addition/rational scalar
relation holds on one common conull actual completed carrier. -/
theorem actualRNGramFiberLinear_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      (∀ j k m,w j+w k=w m→actualGramFiberBasis G h.1 h.2 j+actualGramFiberBasis G h.1 h.2 k=actualGramFiberBasis G h.1 h.2 m)∧
      (∀ j k (c:ℚ×ℚ),actualRatComplex c•w j=w k→
        actualRatComplex c•actualGramFiberBasis G h.1 h.2 j=actualGramFiberBasis G h.1 h.2 k):=by
  filter_upwards [actualRNGram_roster_add_ae p P hDense hGround hTrans w,
    actualRNGram_roster_ratSmul_ae p P hDense hGround hTrans w] with l ha hs
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  constructor
  · intro j k m he
    apply actualGramFiber_ext_basis
    intro i
    rw [inner_add_right,actualGramFiberBasis_read,actualGramFiberBasis_read,actualGramFiberBasis_read]
    exact (ha i j k m he).symm
  · intro j k c he
    apply actualGramFiber_ext_basis
    intro i
    rw [inner_smul_right,actualGramFiberBasis_read,actualGramFiberBasis_read]
    exact (hs i j k c he).symm

#print axioms XuGap.actualGramFiber_ext_basis
#print axioms XuGap.actualRNGramFiberLinear_ae
end XuGap
