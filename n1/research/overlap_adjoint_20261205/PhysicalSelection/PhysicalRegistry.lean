import PhysicalSelection.CountedWords
import XuGap.OriginalRNPhysicalBasisSelectedBare851
import XuGap.OriginalRNPhysicalLorentzSequence851

/-! The charge, field and grade parameters follow OriginalRNPhysicalBasisSelectedBare851
at blob 3ee9382b6917766e8400685ce6ab866378003597. Populate the U18 registry using
the actual selected operators, a dense list of compact words and the selected cut. -/
noncomputable section
open Set Filter Topology
open scoped CompactlySupported BigOperators InnerProductSpace
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 1800000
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
local notation "F0" => originalRNPhysicalBasisSelectedFields851 (fun i:I=>P0.P (g i)) F B M b C hRead hM hLin hGen hCharge nΓ hΓ hU Ω hΩ hEven
variable (T:ActualOriginalPoincareFiber (L:=G) C.spectrum) (hPos:T.P=P0.P) (hMom:T.G=P0.G)
 (a:G→*Module.End ℂ W) (z:G) (hOrig:ActualPrimaryBareFiber F P0 a z)
 (hW:∀ i,OriginalRNReadEq851
   (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) C.R
   (P0.W (g i):H→L[ℂ]H) (T.W (g i):K→L[ℂ]K))
 (hGround:C.spectrum.cut 0 Ω=Ω)
 (hFixed:∀ g,T.W g Ω=Ω)

variable [TopologicalSpace.SeparableSpace K] [FrechetUrysohnSpace G]
  (hg : DenseRange g) (hG : Continuous P0.G)
  (hLabel : ∀ i : Bool × W, ∃ A : Finset J, ∃ c : G → J → ℂ,
    (∀ j ∈ A, Continuous (fun l => c l j)) ∧
    ∀ l f, (F.smear (i.1, a l i.2) f).act = ∑ j ∈ A, c l j • (F.smear (b j) f).act)
  (hTest : ∀ f : SpaceTest, Continuous (fun l : G => actualShapePush (P0.P l) f))

include hOrig hW hGround hFixed hPos hMom hg hG hLabel hTest in
theorem physical_registry
    (hDense : Dense (↑((F0).generated.map C.spectrum.resolution.smooth.subtype) : Set K))
    (hOdd : ∃ w : K, w ≠ 0 ∧ (Γ) w = -w)
    (rank : ∀ w : K, C.spectrum.cut 0 w = ⟪(Ω : K),w⟫_ℂ • (Ω : K)) :
    ∃ R : ActualRNU18Registry C.spectrum W G,
      R.F = R0 ∧ R.Ω = Ω ∧ R.A = T ∧ R.a = a ∧ R.z = z ∧
      R.Q = Q ∧ R.B = Bar ∧ R.T = Γ ∧ R.sector.fields = F0 := by
  have bare : ActualPrimaryBareFiber F0 T a z :=
    originalRNPhysicalBasisSelectedBare851 P0 g F B M b C hRead hM hLin hGen hCharge nΓ hΓ hU
      Ω hΩ hEven T hPos hMom a z hOrig hW hGround hFixed
      (fun l i f _ => originalRNPhysicalLorentzSequence851 P0 g hg hG F M b hM
        (fun l i => (i.1, a l i.2)) hLabel hTest l i f) hDense hOdd
  obtain ⟨w,hd⟩ := counted_words (F0) hDense
  have hw (n : ℕ) : C.spectrum.cut 0 ((F0).word (w n)) ∈ Submodule.span ℂ ({(Ω : K)} : Set K) := by
    rw [rank]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  let R : ActualRNU18Registry C.spectrum W G :=
    ⟨R0,Q,Bar,hS,Γ,hI,hA,hC,Ω,hΩ,hEven,hQ,hBar,hHom,T,a,z,bare,w,hd,hw⟩
  exact ⟨R,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms XuGap.NativeSchwartz.physical_registry
end XuGap.NativeSchwartz
