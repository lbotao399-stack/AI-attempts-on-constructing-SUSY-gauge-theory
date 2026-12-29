import XuGap.OriginalRNPhysicalBasisSelectedFields851
import XuGap.OriginalRNPhysicalBasisLorentz851
import XuGap.OriginalRNPhysicalBasisGrade851
import XuGap.ActualCommonRNSelectedBareFromOddState
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
open scoped CompactlySupported BigOperators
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
 (hSeq:∀ (l:G) (i:Bool×W) (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
   ∃ e:ℕ→I,∃ q:ℝ, Tendsto (g ∘ e) atTop (𝓝 l) ∧ 0≤q ∧
     EnergyLipschitz (P0.G l) q ∧ (∀ n,EnergyLipschitz (P0.G (g (e n))) q) ∧
     ∀ k,Tendsto (fun n=>(originalU06RNFullRegister851 (M (i.1,a (g (e n)) i.2))
      (actualShapePush (P0.P (g (e n))) f)).cols k) atTop
     (𝓝 ((originalU06RNFullRegister851 (M (i.1,a l i.2)) (actualShapePush (P0.P l) f)).cols k)))
include hOrig in
theorem originalRNPhysicalBasisCentralColumns851 (i:Bool×W)(f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ))(j:ℕ):
    ((R0).forward (i.1,a z i.2) f).cols j=actualRNFieldParityScalar (F.parity i)•((R0).forward i f).cols j:=by
  have hc:=hOrig.centralSmear i f hf
  have he:(originalU06RNFullRegister851 (M (i.1,a z i.2)) f).act=
      actualRNFieldParityScalar (F.parity i)•(originalU06RNFullRegister851 (M i) f).act:=by
    rw [originalU06RNFullRegister_act851,originalU06RNFullRegister_act851,←hM,←hM]
    cases hp:F.parity i
    · simpa [hp,actualRNFieldParityScalar] using hc
    · change (F.smear (i.1,a z i.2) f).act=(-1:ℂ)•(F.smear i f).act
      calc
        _= -(F.smear i f).act := by simpa only [hp,if_true] using hc
        _= (-1:ℂ)•(F.smear i f).act := (neg_one_smul ℂ ((F.smear i f).act : Module.End ℂ S.resolution.smooth)).symm
  exact originalRNSelectedSpinScalar851 D0 C.R C.smulClosed C.smulLaw
    (originalU06RNFullRegister851 (M (i.1,a z i.2)) f) (originalU06RNFullRegister851 (M i) f)
    ((R0).forward (i.1,a z i.2) f) ((R0).forward i f)
    (originalRNPhysicalBasisFieldRead851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin (i.1,a z i.2) f)
    (originalRNPhysicalBasisFieldRead851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin i f)
    he (originalU06RNFullSupport851 (M (i.1,a z i.2)) f) (originalU06RNFullSupport851 (M i) f) j

include hOrig hW hGround hFixed hSeq hPos hMom in
theorem originalRNPhysicalBasisSelectedBare851
    (hDense:Dense (↑((F0).generated.map C.spectrum.resolution.smooth.subtype):Set K))
    (hOdd:∃ w:K,w≠0∧(Γ) w= -w):ActualPrimaryBareFiber F0 T a z:=by
  exact actualRNSelectedBareFromOddState R0 Q Bar hS Γ hI hA hC Ω hΩ hEven hQ hBar hHom T a z
    hGround hFixed hOrig.central
    (fun x=>by rw [hPos]; exact hOrig.centralPosition x)
    (fun i f hf j=>originalRNPhysicalBasisCentralColumns851 P0 g F B M b C hRead hM hLin a z hOrig i f hf j)
    (fun i f _ x k=>originalRNPhysicalBasisTranslation851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin i f x k)
    (fun l i f hf k w=>by
      obtain ⟨e,q,he,hq,hL,hLa,hCols⟩:=hSeq l i f hf
      exact originalRNPhysicalBasisLorentzAll851 P0 g B M b C hRead F hM hLin T hPos hMom
        (fun g i=>(i.1,a g i.2)) hW hOrig.transformAtom i f hf l e he q hq hL hLa hCols k w)
    hDense hOdd
#print axioms originalRNPhysicalBasisCentralColumns851
#print axioms originalRNPhysicalBasisSelectedBare851
end
end XuGap.NativeSchwartz
