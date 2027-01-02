import SelectedSector.FromBasis
import SelectedSector.Links
import SelectedSector.WordAction

/-! The charge family, stress labels and the word roster have the same
spectral receiver as the original physical heat data. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H K W J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [AddCommGroup W] [Module ℂ W] [Encodable J] [Encodable I]
 {S:JointSpectrum H}
 {G:Type} [Group G] [TopologicalSpace G] (P0:ActualOriginalPoincareFiber (L:=G) S) (g:I→G)
 (F:ContinuumFields S.resolution (Bool×W)) (B:ℕ→H→L[ℂ]H)
 (M:Bool×W→OriginalU06HeatFamily851 S) (b:J→Bool×W)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n)) (C.spectrum.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n)))
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (hGen:∀ j,IsTranslationGenerator S j (F.susy.P j))
 (hCharge:∀ e i k,originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff e i k∈
    closure (range (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b)))))
 (nΓ:ℕ) (hΓ:B nΓ=F.grade.sign)
 (hU:∀ x,Commute F.grade.sign (S.U x))
 (Ω:C.spectrum.resolution.smooth) (hΩ:‖(Ω:K)‖=1)
 (hEven:originalRNPhysicalBasisGrade851 (fun i:I=>P0.P (g i)) B M b C F nΓ hΓ Ω=Ω)
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 (fun i:I=>P0.P (g i)) S C.spectrum D0 C.R hRead
local notation "hBand" => originalRNPhysicalReadBand851 (fun i:I=>P0.P (g i)) S C.spectrum D0 C.R hOld
local notation "R0" => originalRNPhysicalBasisContinuum851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin
local notation "Γ" => originalRNPhysicalBasisGrade851 (fun i:I=>P0.P (g i)) B M b C F nΓ hΓ
local notation "Q" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge false
local notation "Bar" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge true
local notation "hS" => originalRNPhysicalSelectedChargeFamily_laws851 F hGen C hBand hCharge
local notation "hC" => originalRNPhysicalBasisGrade_comm851 (fun i:I=>P0.P (g i)) B M b C hRead F nΓ hΓ hU
local notation "hI" => originalRNPhysicalBasisGrade_inv851 (fun i:I=>P0.P (g i)) B M b C hRead F nΓ hΓ
local notation "hA" => originalRNPhysicalBasisGrade_adj851 (fun i:I=>P0.P (g i)) B M b C F nΓ hΓ
local notation "hT" => originalRNPhysicalBasisGrade_read851 (fun i:I=>P0.P (g i)) B M b C F nΓ hΓ
local notation "hQ" => originalRNPhysicalSelectedChargeFamily_grade851 F hGen C hBand hCharge Γ hT
  (fun j=>actualSectorsReadComm S F.grade.sign hU (slice_bounded j)) false
local notation "hBar" => originalRNPhysicalSelectedChargeFamily_grade851 F hGen C hBand hCharge Γ hT
  (fun j=>actualSectorsReadComm S F.grade.sign hU (slice_bounded j)) true
local notation "hHom" => originalRNPhysicalBasisGrade_hom851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin nΓ hΓ hU
variable (T:ActualOriginalPoincareFiber (L:=G) C.spectrum) (hPos:T.P=P0.P) (hMom:T.G=P0.G)
 (a:G→*Module.End ℂ W) (z:G) (hOrig:ActualPrimaryBareFiber F P0 a z)
 (hW:∀ i,OriginalRNReadEq851
   (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) C.R
   (P0.W (g i):H→L[ℂ]H) (T.W (g i):K→L[ℂ]K))
 (hFixed:∀ g,T.W g Ω=Ω)
 (hSeq:∀ (l:G) (i:Bool×W) (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
   ∃ e:ℕ→I,∃ q:ℝ, Tendsto (g ∘ e) atTop (𝓝 l) ∧ 0≤q ∧
     EnergyLipschitz (P0.G l) q ∧ (∀ n,EnergyLipschitz (P0.G (g (e n))) q) ∧
     ∀ k,Tendsto (fun n=>(originalU06RNFullRegister851 (M (i.1,a (g (e n)) i.2))
      (actualShapePush (P0.P (g (e n))) f)).cols k) atTop
     (𝓝 ((originalU06RNFullRegister851 (M (i.1,a l i.2)) (actualShapePush (P0.P l) f)).cols k)))

local notation "U0" => fromBasis P0 g F B M b C hRead hM hLin hGen hCharge nΓ hΓ hU Ω hΩ hEven
  T hPos hMom a z hOrig hW hFixed hSeq

theorem fromBasis_links : Links C U0 M (hGen 0) := by
  refine ⟨hM,rfl,rfl,hBand,?_,?_⟩
  · exact originalRNPhysicalBasisFieldRead851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin
  · intro e i j
    cases e
    · exact originalRNPhysicalSelectedChargeFamily_read851 F hGen C hBand hCharge false i j
    · exact originalRNPhysicalSelectedChargeFamily_read851 F hGen C hBand hCharge true i j

theorem fromBasis_words (A : ℕ → ActualGroundAtom F)
    (hv : v 0 = Ω)
    (he : Acts A C.spectrum v (fun i f => (originalU06RNFullRegister851
      (originalRNPhysicalBasisActualHeat851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin i) f).act))
    (l : List ℕ) : v (wordIndex l) = value (U0).fields (l.map A) :=
  Acts.values A C.spectrum v (U0).fields hv he l

#print axioms XuGap.SelectedSector.fromBasis_links
#print axioms XuGap.SelectedSector.fromBasis_words
end XuGap.SelectedSector
