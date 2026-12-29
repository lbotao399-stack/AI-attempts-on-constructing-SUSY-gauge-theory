import XuGap.ActualOriginalPhysicalCatalogueWordReceiver
import XuGap.ActualOriginalCatalogueSelectedDense
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology MeasureTheory
variable {H ι J Λ I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable I] [Encodable J] [Nonempty J] (L:I→Momentum→Momentum)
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
 (f:ℕ→SpaceTest) (hf:∀ n,HasCompactSupport (⇑(f n):Momentum→ℂ))
 (O:ℕ→H→L[ℂ]H) (B:ℕ→H→L[ℂ]H)
 (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))
local notation "B0" => originalRNPhysicalHeatSeed851 L B (M ∘ b)
local notation "D" => actualCompleteSpectralSeed S B0
local notation "v" => actualOriginalCatalogueWordRoster F b f hf
local notation "base" => actualCombinedSourceBase (F.vacuum:H) v (fun n=>O n F.vacuum)
local notation "w" => actualCombinedSourceRoster (F.vacuum:H) v (fun n=>O n F.vacuum) D
local notation "a" => actualOriginalCombinedPrefixIndex (J:=J)
local notation "lab" => (fun n:ℕ=>b (Prod.fst (actualOriginalCatalogueAtomDecode (J:=J) n)))
local notation "profile" => (fun n:ℕ=>f (Prod.snd (actualOriginalCatalogueAtomDecode (J:=J) n)))
variable (hF:∀ g:SpaceTest,HasCompactSupport (⇑g:Momentum→ℂ)→
      ∃ e:ℕ→ℕ,Tendsto (fun n=>f (e n)) atTop (𝓝 g))
include hM hLin hDense hGround hTrans hP hB hF in
set_option maxHeartbeats 1800000 in
/-- Same selected K field action plus literal vacuum identifies the
generated representation, not merely selected dense vectors. The
two equations for F0 are rfl in the original selected field constructor. -/
theorem actualOriginalPhysicalCatalogueDense_ae:
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ K:ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
      ∀ hRead:∀ n,OriginalRNReadEq851 D K.R
        (S.read (originalRNPhysicalCutFamily851 L n)) (K.spectrum.read (originalRNPhysicalCutFamily851 L n)),
      ∀ F0:ContinuumFields K.spectrum.resolution ι,
      ((F0.vacuum:actualGramFiber G h.1 h.2)=actualGramFiberBasis G h.1 h.2 0)→
      (∀ i f,(F0.smear i f).act=(originalU06RNFullRegister851
        (originalRNPhysicalBasisActualHeat851 L B M b K hRead F hM hLin i) f).act)→
      Dense (↑(F0.generated.map K.spectrum.resolution.smooth.subtype):Set (actualGramFiber G h.1 h.2)):=by
  filter_upwards [actualOriginalPhysicalCatalogueWord_ae L p P M b hM hLin hDense hGround hTrans hP f hf O B hB,
    actualOriginalCatalogueSelectedDense_ae p P M b hM hLin hDense hGround hTrans f hf hF (fun n=>O n F.vacuum) D] with x hx hd
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro K hRead F0 h0 hAct
  obtain ⟨hV,hW⟩:=hx h K hRead
  let A0:ℕ→F0.fields univ:=actualOriginalCatalogueAtomAt F0 b f hf
  apply hd h K.spectrum F0 A0 hV h0
  intro n l
  change (((F0.smear (lab n) (profile n)).act ⟨actualGramFiberBasis G h.1 h.2 (a l),hV l⟩):actualGramFiber G h.1 h.2)=_
  rw [hAct]
  exact hW n l
#print axioms actualOriginalPhysicalCatalogueDense_ae
end
end XuGap.NativeSchwartz
