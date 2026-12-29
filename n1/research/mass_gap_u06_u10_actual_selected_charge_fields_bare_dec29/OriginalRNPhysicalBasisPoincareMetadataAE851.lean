import XuGap.OriginalRNPhysicalBasisBinding851
import XuGap.OriginalRNPhysicalPoincareMetadataGround851
import XuGap.OriginalRNPhysicalApproximateUnitGeneric851
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H ι J Λ I L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable I] [Encodable J] [Group L] [TopologicalSpace L]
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
 (P0:ActualOriginalPoincareFiber (L:=L) S)
 (g:I→L) (hg:DenseRange g)
 (A:ℕ→H→L[ℂ]H)
 (hAComm:∀ n U,MeasurableSet U→Commute (p U) (A n))
 (hWComm:∀ l U,MeasurableSet U→Commute (p U) (P0.W l:H→L[ℂ]H))
 (hCU:∀ n,Continuous (fun l:L=>(P0.W l:H→L[ℂ]H)*A n))
 (hPcont:Continuous (fun z:L×Momentum=>P0.P z.1 z.2))
 (hUB:∀ n,‖A n‖≤1)
 (hUS:∀ v:H,Tendsto (fun n=>A n v) atTop (𝓝 v))
 (hUG:∀ l n,(P0.W l:H→L[ℂ]H)*A n*S.cut 0=S.cut 0)
local notation "Lpos" => (fun i:I=>P0.P (g i))
local notation "M0" => (M ∘ b)
local notation "Bg" => originalRNGroupSeed851 B P0.W g A
local notation "B0" => originalRNPhysicalHeatSeed851 Lpos Bg M0
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S:=S) base B0
include hM hDense hGround hTrans hP h0 hB hg hAComm hWComm hCU hPcont hUB hUS hUG in
set_option maxHeartbeats 1000000 in
/-- One selected actual K and actual Poincare W, on the original full graph center and
same physical fields, original integrated sequence A. No selected approximate unit premise. -/
theorem originalRNPhysicalBasisPoincareMetadataAE851:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∃ K:ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
      (∀ n,OriginalRNReadEq851 D K.R
        (S.read (originalRNPhysicalCutFamily851 Lpos n))
        (K.spectrum.read (originalRNPhysicalCutFamily851 Lpos n))) ∧
      (∀ z,K.spectrum.cut 0 z=⟪actualGramFiberBasis G h.1 h.2 0,z⟫_ℂ•actualGramFiberBasis G h.1 h.2 0) ∧
      ∃ T:ActualOriginalPoincareFiber (L:=L) K.spectrum, T.P=P0.P ∧ T.G=P0.G ∧
        (∀ i,OriginalRNReadEq851 D K.R (P0.W (g i):H→L[ℂ]H) (T.W (g i):actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2)) ∧
        ∀ l z,K.spectrum.cut 0 z=z→T.W l z=z:=by
  have hBg:∀ n U,MeasurableSet U→Commute (p U) (Bg n):=fun n U hU=>
    originalRNGroupSeed_center851 B P0.W g A (p U)
      (fun n=>hB n U hU) (fun n=>hAComm n U hU) (fun l=>hWComm l U hU) n
  let idx:=fun n=>originalRNGroupCompleteCode851 (ι:=J) (.inr (.inl n):OriginalRNGroupIndex851 I)
  have hIdx (n:ℕ):D (idx n)=A n:=originalRNGroupCompleteRead851 Lpos M0 B P0.W g A _
  have hStrong (z:H):Tendsto (fun n=>D (idx n) z) atTop (𝓝 z):=
    (hUS z).congr' (Eventually.of_forall fun n=>congrArg (fun T:H→L[ℂ]H=>T z) (hIdx n).symm)
  have hStep:∀ n i,w (actualRNPrimitiveRoster_step n i)=D n (w i):=actualRNPrimitiveRoster_step_read base D
  obtain ⟨σ,_,hAp⟩:=originalRNPhysicalApproximateUnitGeneric851 p P hDense hGround hTrans w D
    actualRNPrimitiveRoster_step hStep idx hStrong
  filter_upwards [originalRNPhysicalBasisBinding851 Lpos p P M b hM hDense hGround hTrans hP base Bg h0 hBg,hAp] with l hl hp
  intro h
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  obtain ⟨C,hC,hE⟩:=hl h
  refine ⟨C,hC,hE,?_⟩
  let T:=fun n=>C.R ⟨D (idx n),subset_closure (mem_range_self _)⟩
  have ht (n:ℕ):‖T n‖≤1:=by
    have hh:=originalRNReadEq_norm851 D C.R C.smulClosed C.smulLaw C.cost
      (show OriginalRNReadEq851 D C.R (D (idx n)) (T n) from ⟨_,rfl⟩)
    rw [hIdx] at hh
    exact hh.trans (hUB n)
  have hApprox₀:=hp h T (fun n i=>C.basis (idx n) i)
    (fun n v=>((T n).le_of_opNorm_le (ht n) v).trans_eq (one_mul _))
  have hApprox (z:actualGramFiber G h.1 h.2):
      Tendsto (fun n=>C.R ⟨A (σ n),subset_closure
        (⟨idx (σ n),hIdx (σ n)⟩:A (σ n)∈range D)⟩ z) atTop (𝓝 z):=
    (hApprox₀ z).congr' (Eventually.of_forall fun n=>congrArg (fun x:closure (range D)=>C.R x z)
      (Subtype.ext (hIdx (σ n))))
  exact originalRNPhysicalPoincareMetadataGround851 P0 g hg M0 B A hCU hPcont C hC σ hApprox hUG
#print axioms originalRNPhysicalBasisPoincareMetadataAE851
end XuGap.NativeSchwartz
