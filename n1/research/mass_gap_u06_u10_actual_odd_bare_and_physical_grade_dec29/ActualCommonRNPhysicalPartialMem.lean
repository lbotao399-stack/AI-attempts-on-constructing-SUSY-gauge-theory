import XuGap.ActualCommonRNPhysicalPartialRead
import XuGap.OriginalRNPhysicalBasisBinding851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
variable {H ι J Λ I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable I] [Encodable J] (L:I→Momentum→Momentum)
 {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
 [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (hP:ActualCentralPVMCyclicSimple (F:=F) p)
 (base:ℕ→H) (B:ℕ→H→L[ℂ]H)
 (h0:base 0=F.vacuum)
 (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))
local notation "B0" => originalRNPhysicalHeatSeed851 L B (M ∘ b)
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S:=S) base B0
include P hM hLin hDense hGround hTrans hP h0 hB in
/-- Actual original finite-column partial operators belong to the same
deterministic original closure. The proof uses existence of a valid
actual K from the common probability measure; no choice of a different
physical representation enters this closure-membership fact. -/
theorem actualRNPhysicalPartialMem (i:ι) (f:SpaceTest) (n:ℕ):
    (∑ j∈Finset.range n,(originalU06RNFullRegister851 (M i) f).cols j*S.resolution.band j)∈closure (range D):=by
  letI:=actualCommonCenterMeasure_probability p P
  have hae:=actualRNGramGood_ae p P w hDense hGround hTrans
  have hb:=originalRNPhysicalBasisBinding851 L p P M b hM hDense hGround hTrans hP base B h0 hB
  obtain ⟨l,hl,hbl⟩:=(hae.and hb).exists
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G hl.1 hl.2
  letI:=actualGramFiberInner G hl.1 hl.2
  letI:=actualGramFiber_complete G hl.1 hl.2
  obtain ⟨C,hC,_⟩:=hbl hl
  exact (actualRNPhysicalPartialRead L M b B C hC F hM hLin i f n).choose
#print axioms actualRNPhysicalPartialMem
end
end XuGap.NativeSchwartz
