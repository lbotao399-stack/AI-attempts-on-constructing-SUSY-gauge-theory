import XuGap.ActualCommonRNSpectralClosureData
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
include hg hCU hPcont hRead hApprox in
/-- One actual selected Poincare action from the same closure and exact selected SNAG.
Strong group extension uses literal original integrated approximate unit A. -/
theorem originalRNPhysicalPoincareMetadata851:
    ∃ T:ActualOriginalPoincareFiber (L:=L) C.spectrum, T.P=P0.P ∧ T.G=P0.G ∧
      (∀ l z,Tendsto (fun n=>C.R ⟨(P0.W l:H→L[ℂ]H)*A (σ n),
        originalRNGroupDenseMem851 Lpos M B P0.W g A l (σ n) hg (hCU (σ n))⟩ z) atTop (𝓝 (T.W l z))) ∧
      (∀ i,OriginalRNReadEq851 D C.R (P0.W (g i):H→L[ℂ]H) (T.W (g i):K→L[ℂ]K)):=by
  have hOne:(P0.W 1:H→L[ℂ]H)=1:=by
    ext z
    exact P0.one z
  have hProd:∀ l m,(P0.W l:H→L[ℂ]H)*(P0.W m:H→L[ℂ]H)=(P0.W (l*m):H→L[ℂ]H):=by
    intro l m
    ext z
    exact (P0.prod l m z).symm
  have hMem (n:ℕ):A (σ n)∈closure (range D):=subset_closure
    ⟨originalRNGroupCompleteCode851 (ι:=ι) (.inr (.inl (σ n)):OriginalRNGroupIndex851 I),
      originalRNGroupCompleteRead851 Lpos M B P0.W g A _⟩
  have hUMem(l:L)(n:ℕ):(P0.W l:H→L[ℂ]H)*A (σ n)∈closure (range D):=
    originalRNGroupDenseMem851 Lpos M B P0.W g A l (σ n) hg (hCU (σ n))
  obtain ⟨U,hU,h1,hp,hS,hReg⟩:=originalRNActualMultiplierRep851 D C.R C.cont.continuous
    C.mulClosed C.mulLaw C.addClosed C.smulClosed C.addLaw C.smulLaw C.starClosed C.starLaw
    P0.W hOne hProd (A ∘ σ) hMem hUMem (fun n=>hCU (σ n)) hApprox
  have hW (i:I):OriginalRNReadEq851 D C.R (P0.W (g i):H→L[ℂ]H) (U (g i):K→L[ℂ]K):=by
    have hm:(P0.W (g i):H→L[ℂ]H)∈closure (range D):=subset_closure
      ⟨originalRNGroupCompleteCode851 (ι:=ι) (.inr (.inr (.inl i)):OriginalRNGroupIndex851 I),
        originalRNGroupCompleteRead851 Lpos M B P0.W g A _⟩
    exact ⟨hm,(hReg _ hm).symm⟩
  let hOld:=originalRNPhysicalCutReadOld851 Lpos S C.spectrum D C.R hRead
  let T:=originalRNSelectedPoincareActual851 P0 C.spectrum U hS h1
    (fun l m z=>(hp l m z).symm) g hg hPcont D C.R C.mulClosed C.mulLaw hW
    (originalRNPhysicalReadMoved851 Lpos S C.spectrum D C.R hOld)
    (originalRNPhysicalReadMove851 Lpos S C.spectrum D C.R hOld)
  exact ⟨T,rfl,rfl,hU,hW⟩
#print axioms originalRNPhysicalPoincareMetadata851
end
end XuGap.NativeSchwartz
