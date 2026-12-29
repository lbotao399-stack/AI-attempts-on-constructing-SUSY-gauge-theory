import XuGap.OriginalRNPhysicalSpectrumBinding851
import XuGap.OriginalRNPhysicalGroundCode851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
variable {H ι J Λ I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable I] [Encodable J] (L:I→Momentum→Momentum)
 {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
 [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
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
local notation "M0" => (M ∘ b)
local notation "B0" => originalRNPhysicalHeatSeed851 L B M0
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S:=S) base B0
include hM hDense hGround hTrans hP h0 hB in
/-- Countable original basis label roster, with arbitrary original full labels ι.
The actual PVM is defined by all original fields, not only this basis. -/
theorem originalRNPhysicalBasisBinding851:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∃ K:ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
      (∀ n,OriginalRNReadEq851 D K.R
        (S.read (originalRNPhysicalCutFamily851 L n))
        (K.spectrum.read (originalRNPhysicalCutFamily851 L n))) ∧
      ∀ z,K.spectrum.cut 0 z=⟪actualGramFiberBasis G h.1 h.2 0,z⟫_ℂ•actualGramFiberBasis G h.1 h.2 0:=by
  have hu:∀ A,MeasurableSet A→∀ x,Commute (p A) (S.U x):=fun A ha=>
    actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p A) (P.graph A ha)
  have hb:∀ n A,MeasurableSet A→Commute (p A) (originalU06AlgebraSeed851 B M0 n):=by
    intro n A ha
    exact originalU06Seed_center851 B M0 (p A) (fun j=>hB j A ha)
      (fun i r hr=>originalU06ActualPVMHeat851 F M hM hDense hGround hTrans p P A ha (b i) (by exact_mod_cast hr))
      (fun r hr=>actualSectorsReadComm S (p A) (hu A ha)
          (originalWordHeatBounded851 (by exact_mod_cast hr))) n
  have hw:w 0=F.vacuum:=(originalRNPhysicalRosterAnchor851 L M0 base B).trans h0
  let cutCode:=originalRNPhysicalGroundIndex851 I
  let rr:=actualRNPrimitiveRoster_step cutCode
  have hr:∀ i,w (rr i)=S.cut 0 (w i):=originalRNPhysicalGroundRosterStep851 L M0 base B
  filter_upwards [originalRNPhysicalSpectrumBinding851 L p P hDense hGround hTrans base
      (originalU06AlgebraSeed851 B M0) hb hu,
      actualRNGroundCut_rankOne_ae p P hDense hGround hTrans hP w hw rr hr] with l hl hp
  intro h
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  obtain ⟨C,hC⟩:=hl h
  change ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2) actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0) at C
  obtain ⟨T,hT,hRank⟩:=hp h
  refine ⟨C,hC,?_⟩
  have he:D cutCode=S.cut 0:=originalRNPhysicalGroundCode851 L M0 B
  obtain ⟨hc,hec⟩:=originalRNPhysicalCutRead851 L S C.spectrum D C.R hC 0
  have hec' : C.R ⟨S.cut 0,by simpa only [Nat.cast_zero] using hc⟩=C.spectrum.cut 0:=by
    simpa only [Nat.cast_zero] using hec
  have heq : C.spectrum.cut 0=T:=by
    apply actualGramFiber_boundedUnique
    intro i
    rw [←hec',hT,←C.basis cutCode i]
    exact congrArg (fun x:closure (range D)=>C.R x (actualGramFiberBasis G h.1 h.2 i)) (Subtype.ext he.symm)
  intro z
  rw [heq,hRank]
#print axioms originalRNPhysicalBasisBinding851
end
end XuGap.NativeSchwartz
