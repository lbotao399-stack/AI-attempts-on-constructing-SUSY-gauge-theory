import XuGap.ActualCommonRNSpectralClosureDataAE
import XuGap.ActualCommonRNSpectralCompleteSeed
import XuGap.ActualCommonRNPrimitiveRoster
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap.NativeSchwartz
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (base:ℕ→H) (B:ℕ→H→L[ℂ]H)
  (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))

def actualOriginalSpectralVectorRoster:=actualRNPrimitiveRoster base (actualCompleteSpectralSeed S B)
include hDense hGround hTrans hB in
/-- The original central PVM, actual initial physical word roster and
countable actual original operator seed now construct the literal
C*-closure AND selected spectrum. Countable compact unit/dense reads,
the true star syntax, and vector closure are generated here rather than
assumed independently. -/
theorem actualOriginalClosureSpectrum_ae:
    let D:=actualCompleteSpectralSeed S B
    let w:=actualOriginalSpectralVectorRoster (S:=S) base B
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      Nonempty (ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B)):=by
  dsimp only
  let D:=actualCompleteSpectralSeed S B
  let w:=actualOriginalSpectralVectorRoster (S:=S) base B
  have hD:∀ n A,MeasurableSet A→Commute (p A) (D n):=by
    intro n A hA
    have hU:=actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p A) (P.graph A hA)
    exact actualCompleteSpectralSeed_center S B (p A) (by rw [ContinuousLinearMap.star_eq_adjoint,P.adjoint A hA]) (fun n=>hB n A hA) hU n
  let seed:=actualCompactSeed S (actualUnitSeed S B)
  have hClosed(n m:ℕ)(c:ℚ×ℚ):=
    originalRNStarOpRoster_closed851 seed n m c
  apply actualRNClosureSpectrum_ae p P hDense hGround hTrans w D actualRNPrimitiveRoster_step
    (actualRNPrimitiveRoster_step_read base D) (actualCompleteSpectralUnitCode)
    (actualCompleteSpectralUnit_read S B) (actualCompleteSpectralReal_mem S B) hD
  · intro n m;exact (hClosed n m 0).2.2.1
  · intro n m;exact (hClosed n m 0).2.2.2.1
  · intro n m;exact (hClosed n m 0).2.1
  · intro n;exact (hClosed n n 0).2.2.2.2.2
  · intro c n;exact (hClosed n n c).2.2.2.2.1

#print axioms actualOriginalClosureSpectrum_ae
end XuGap.NativeSchwartz
