import XuGap.ActualCommonRNPhysicalPartialMem
import XuGap.ActualCommonRNPhysicalSelectedBandCode
import XuGap.ActualCommonRNTrueWordFieldAction
import XuGap.ActualCommonRNTrueWordRapid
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
include hM hLin hDense hGround hTrans hP h0 hB in
set_option maxHeartbeats 1200000 in
/-- The countable actual original physical words have the EXACT selected
smooth field action in every valid original closure K on one common
conull set. All spectral inputs and full-column reads are discharged
from the same literal original basis heat registry, even for arbitrary
full physical label ι. -/
theorem actualRNPhysicalTrueWordAction_ae (a k:ℕ→ℕ) (lab:ℕ→ι) (f:ℕ→SpaceTest)
    (hv:∀ j,S.resolution.Rapid (w (a j)))
    (ha:∀ j,(((F.smear (lab j) (f j)).act ⟨w (a j),hv j⟩):H)=w (k j)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ K:ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
      ∀ hRead:∀ n,OriginalRNReadEq851 D K.R
        (S.read (originalRNPhysicalCutFamily851 L n))
        (K.spectrum.read (originalRNPhysicalCutFamily851 L n)),
      ∃ hV:∀ j,K.spectrum.resolution.Rapid (actualGramFiberBasis G h.1 h.2 (a j)),
        ∀ j,(((originalU06RNFullRegister851
          (originalRNPhysicalBasisActualHeat851 L B M b K hRead F hM hLin (lab j)) (f j)).act
            ⟨actualGramFiberBasis G h.1 h.2 (a j),hV j⟩):actualGramFiber G h.1 h.2)=
          actualGramFiberBasis G h.1 h.2 (k j):=by
  let A:=fun j=>originalU06RNFullRegister851 (M (lab j)) (f j)
  have hMem(j n:ℕ): (∑ i∈Finset.range n,(A j).cols i*S.resolution.band i)∈closure (range D):=
    actualRNPhysicalPartialMem L p P M b hM hLin hDense hGround hTrans hP base B h0 hB (lab j) (f j) n
  have hAct(j:ℕ):(((A j).act ⟨w (a j),hv j⟩):H)=w (k j):=by
    dsimp [A]
    rw [originalU06RNFullRegister_act851,←hM]
    exact ha j
  let bandIdx:=fun j i=>actualRNPrimitiveRoster_step (actualRNPhysicalBandIndex I j) (a i)
  have hBand(j i:ℕ):w (bandIdx j i)=S.resolution.band j (w (a i)):=
    actualRNPhysicalBandRosterStep L (M ∘ b) base B j (a i)
  filter_upwards [actualRNTrueWordRapid_ae p P hDense hGround hTrans w a bandIdx hv hBand,
    actualRNTrueWordFieldAction_ae p P hDense hGround hTrans w D actualRNPrimitiveRoster_step
      (actualRNPrimitiveRoster_step_read base D) A a k hv hAct hMem] with l hRapid hAction
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro K hRead
  have hSelBand(j i:ℕ):K.spectrum.resolution.band j (actualGramFiberBasis G h.1 h.2 (a i))=
    actualGramFiberBasis G h.1 h.2 (bandIdx j i):=
    actualRNPhysicalSelectedBandRosterStep L (M ∘ b) B K hRead j (a i)
  have hV:=hRapid h K.spectrum hSelBand
  refine ⟨hV,?_⟩
  let N:=fun j=>originalU06RNFullRegister851
    (originalRNPhysicalBasisActualHeat851 L B M b K hRead F hM hLin (lab j)) (f j)
  apply hAction h K.R K.cont.continuous K.basis K.spectrum N _ hV
  intro j n
  exact (actualRNPhysicalPartialRead L M b B K hRead F hM hLin (lab j) (f j) n).choose_spec
#print axioms actualRNPhysicalTrueWordAction_ae
end
end XuGap.NativeSchwartz
