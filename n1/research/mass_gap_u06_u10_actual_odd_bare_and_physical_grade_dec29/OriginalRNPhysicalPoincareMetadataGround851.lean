import XuGap.OriginalRNPhysicalPoincareMetadata851
import XuGap.OriginalRNMultiplierGround851
import XuGap.OriginalRNPhysicalGroupSeed851
import XuGap.OriginalRNActualMultiplierRep851
import XuGap.OriginalRNSelectedPoincareActual851
import XuGap.OriginalRNPhysicalCutRead851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
open scoped CompactlySupported
variable {H K ι I L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Group L] [TopologicalSpace L] [Encodable I] [Encodable ι]
 {S:JointSpectrum H} (P0:ActualOriginalPoincareFiber (L:=L) S)
 (g:I→L) (hg:DenseRange g)
 (M:ι→OriginalU06HeatFamily851 S) (B:ℕ→H→L[ℂ]H)
 (A:ℕ→H→L[ℂ]H)
 (hCU:∀ n,Continuous (fun l:L=>(P0.W l:H→L[ℂ]H)*A n))
 (hPcont:Continuous (fun z:L×Momentum=>P0.P z.1 z.2))
local notation "Lpos" => (fun i:I=>P0.P (g i))
local notation "Bg" => originalRNGroupSeed851 B P0.W g A
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S
   (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) (originalRNGroupSeed851 B P0.W g A) M)) v r
   (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) (originalRNGroupSeed851 B P0.W g A) M)))
local notation "D" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 Lpos Bg M)
variable (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) (originalRNGroupSeed851 B P0.W g A) M)) C.R
   (S.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n))
   (C.spectrum.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n)))
 (σ:ℕ→ℕ)
 (hApprox:∀ z:K,Tendsto (fun n=>C.R ⟨A (σ n),
   subset_closure (show A (σ n)∈range (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) (originalRNGroupSeed851 B P0.W g A) M)) from
    ⟨originalRNGroupCompleteCode851 (ι:=ι) (.inr (.inl (σ n)):OriginalRNGroupIndex851 I),
      originalRNGroupCompleteRead851 (fun i:I=>P0.P (g i)) M B P0.W g A _⟩)⟩ z) atTop (𝓝 z))
variable (hGround:∀ l n,(P0.W l:H→L[ℂ]H)*A n*S.cut 0=S.cut 0)
include hg hCU hPcont hRead hApprox hGround in
theorem originalRNPhysicalPoincareMetadataGround851:
    ∃ T:ActualOriginalPoincareFiber (L:=L) C.spectrum, T.P=P0.P ∧ T.G=P0.G ∧
      (∀ i,OriginalRNReadEq851 D C.R (P0.W (g i):H→L[ℂ]H) (T.W (g i):K→L[ℂ]K)) ∧
      ∀ l z,C.spectrum.cut 0 z=z→T.W l z=z:=by
  obtain ⟨T,hPos,hMom,hT,hReadT⟩:=originalRNPhysicalPoincareMetadata851 P0 g hg M B A hCU hPcont C hRead σ hApprox
  refine ⟨T,hPos,hMom,hReadT,?_⟩
  intro l z hz
  let a:=A ∘ σ
  let c:=fun l n=>C.R ⟨(P0.W l:H→L[ℂ]H)*A (σ n),
    originalRNGroupDenseMem851 Lpos M B P0.W g A l (σ n) hg (hCU (σ n))⟩
  have hU(l:L)(n:ℕ):OriginalRNReadEq851 D C.R ((P0.W l:H→L[ℂ]H)*a n) (c l n):=⟨_,rfl⟩
  have hE:OriginalRNReadEq851 D C.R (S.cut 0) (C.spectrum.cut 0):=by
    simpa only [Nat.cast_zero] using originalRNPhysicalCutRead851 Lpos S C.spectrum D C.R hRead 0
  exact originalRNMultiplierGround851 D C.R C.mulClosed C.mulLaw P0.W a c hU T.W hT
    (S.cut 0) (C.spectrum.cut 0) hE (fun l n=>hGround l (σ n)) z hz l
#print axioms originalRNPhysicalPoincareMetadataGround851
end
end XuGap.NativeSchwartz
