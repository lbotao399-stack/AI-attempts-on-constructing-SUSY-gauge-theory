import XuGap.ActualOriginalCataloguePrefix
import XuGap.ActualCommonRNPhysicalTrueWordAction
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
def actualOriginalPhysicalPairCode (j:ℕ):ℕ×List ℕ:=(Encodable.decode j).getD (0,[])
theorem actualOriginalPhysicalPairCode_encode (n:ℕ) (l:List ℕ):
    actualOriginalPhysicalPairCode (Encodable.encode (n,l))=(n,l):=by simp [actualOriginalPhysicalPairCode,Encodable.encodek]
local notation "lab" => (fun n:ℕ=>b (Prod.fst (actualOriginalCatalogueAtomDecode (J:=J) n)))
local notation "profile" => (fun n:ℕ=>f (Prod.snd (actualOriginalCatalogueAtomDecode (J:=J) n)))
include hM hLin hDense hGround hTrans hP hB in
set_option maxHeartbeats 1800000 in
/-- All literal compact words in the actual constructed catalogue
have their physical selected K field action and smooth domain on one
common conull set, not just an abstract countable vector label. -/
theorem actualOriginalPhysicalCatalogueWord_ae:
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
      ∃ hV:∀ l:List ℕ,K.spectrum.resolution.Rapid (actualGramFiberBasis G h.1 h.2 (a l)),
        ∀ n l,(((originalU06RNFullRegister851
          (originalRNPhysicalBasisActualHeat851 L B M b K hRead F hM hLin (lab n)) (profile n)).act
            ⟨actualGramFiberBasis G h.1 h.2 (a l),hV l⟩):actualGramFiber G h.1 h.2)=
          actualGramFiberBasis G h.1 h.2 (a (n::l)):=by
  let aa:=fun j=>a (actualOriginalPhysicalPairCode j).2
  let kk:=fun j=>a ((actualOriginalPhysicalPairCode j).1::(actualOriginalPhysicalPairCode j).2)
  have hv(j:ℕ):S.resolution.Rapid (w (aa j)):=by
    change S.resolution.Rapid (w (a (actualOriginalPhysicalPairCode j).2))
    rw [actualOriginalCombinedPrefix_read F b f hf (fun n=>O n F.vacuum) D]
    exact (F.word _).property
  have ha(j:ℕ):(((F.smear (lab (actualOriginalPhysicalPairCode j).1) (profile (actualOriginalPhysicalPairCode j).1)).act
      ⟨w (aa j),hv j⟩):H)=w (kk j):=
    actualOriginalCombinedPrefix_step F b f hf (fun n=>O n F.vacuum) D _ _
  have h0:base 0=F.vacuum:=rfl
  have hWord:=actualRNPhysicalTrueWordAction_ae L p P M b hM hLin hDense hGround hTrans hP base B h0 hB
    aa kk (fun j=>lab (actualOriginalPhysicalPairCode j).1) (fun j=>profile (actualOriginalPhysicalPairCode j).1) hv ha
  filter_upwards [hWord] with x hx
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro K hRead
  obtain ⟨hR,hAct⟩:=hx h K hRead
  have hV(l:List ℕ):K.spectrum.resolution.Rapid (actualGramFiberBasis G h.1 h.2 (a l)):=by
    simpa only [aa,actualOriginalPhysicalPairCode_encode] using hR (Encodable.encode ((0:ℕ),l))
  refine ⟨hV,fun n l=>?_⟩
  simpa only [aa,kk,actualOriginalPhysicalPairCode_encode] using hAct (Encodable.encode (n,l))
#print axioms actualOriginalPhysicalCatalogueWord_ae
end
end XuGap.NativeSchwartz
