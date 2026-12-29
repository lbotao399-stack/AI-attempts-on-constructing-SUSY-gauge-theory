import XuGap.ActualCommonRNPhysicalGradeCode
import XuGap.OriginalRNPhysicalGroundCode851
import XuGap.ActualCommonRNPrimitiveBasisLinear
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
variable {H ι J Λ I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable I] [Encodable J] (L:I→Momentum→Momentum)
 {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
 [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (base:ℕ→H) (B:ℕ→H→L[ℂ]H) (h0:base 0=F.vacuum)
 (nΓ:ℕ) (hΓ:B nΓ=F.grade.sign)
local notation "B0" => originalRNPhysicalHeatSeed851 L B (M ∘ b)
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S:=S) base B0
local notation "g" => actualRNPrimitiveRoster_step (originalRNPhysicalOldCode851 J I nΓ)
include hDense hGround hTrans h0 in
theorem actualRNPhysicalGradeVacuum_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ K:ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
        originalRNPhysicalBasisGrade851 L B M b K F nΓ hΓ (actualGramFiberBasis G h.1 h.2 0)=actualGramFiberBasis G h.1 h.2 0:=by
  have hv:w 0=F.vacuum:=(originalRNPhysicalRosterAnchor851 L (M ∘ b) base B).trans h0
  have hg:w (g 0)=F.grade.sign (w 0):=actualRNPhysicalGradeStep L B M b F nΓ hΓ base 0
  rw [hv,F.evenVacuum,←hv] at hg
  filter_upwards [actualRNGramFiberLinear_ae p P hDense hGround hTrans w] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro K
  rw [actualRNPhysicalSelectedGradeStep L B M b F nΓ hΓ K]
  have hOne:actualRatComplex ((1,0):ℚ×ℚ)=(1:ℂ):=by
    apply Complex.ext
    · change (((1:ℚ):ℝ)) = (1:ℂ).re; norm_num
    · change (((0:ℚ):ℝ)) = (1:ℂ).im; norm_num
  have hh:actualRatComplex ((1,0):ℚ×ℚ)•w 0=w (g 0):=by rw [hOne,one_smul,hg]
  simpa only [hOne,one_smul] using ((hl h).2 0 (g 0) (1,0) hh).symm
#print axioms actualRNPhysicalGradeVacuum_ae
end
end XuGap.NativeSchwartz
