import XuGap.OriginalRNPhysicalBasisContinuum851
import XuGap.OriginalRNSelectedLorentzLimit851
import XuGap.OriginalRNReadContinuity851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
open scoped CompactlySupported BigOperators
variable {H K ι J I L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable J] [Encodable I] [Group L] [TopologicalSpace L]
 {S:JointSpectrum H} (P0:ActualOriginalPoincareFiber (L:=L) S) (g:I→L)
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S
   (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) v r
   (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851
   (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) C.R
   (S.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n))
   (C.spectrum.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n)))
 (F:ContinuumFields S.resolution ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (T:ActualOriginalPoincareFiber (L:=L) C.spectrum)
 (hPos:T.P=P0.P) (hMom:T.G=P0.G)
 (a:L→ι→ι)
 (hW:∀ i,OriginalRNReadEq851
   (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) C.R
   (P0.W (g i):H→L[ℂ]H) (T.W (g i):K→L[ℂ]K))
 (hLor:∀ l i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ z:S.resolution.smooth,
    P0.action.transform l ((F.smear i f).act z)=
    (F.smear (a l i) (actualShapePush (P0.P l) f)).act (P0.action.transform l z))
local notation "Lpos" => (fun i:I=>P0.P (g i))
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 Lpos B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 Lpos S C.spectrum D0 C.R hRead
local notation "N" => originalRNPhysicalBasisActualHeat851 Lpos B M b C hRead F hM hLin
local notation "R0" => originalRNPhysicalBasisContinuum851 Lpos B M b C hRead F hM hLin
include hW hLor hPos in
theorem originalRNPhysicalBasisLorentzRegistered851 (i:ι) (f:SpaceTest)
 (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (e:I) (j:ℕ) (z:K):
    T.action.transform (g e) (((R0).forward i f).act ⟨C.spectrum.resolution.band j z,C.spectrum.resolution.band_smooth j z⟩)=
      ((R0).forward (a (g e) i) (actualShapePush (T.P (g e)) f)).act
        (T.action.transform (g e) ⟨C.spectrum.resolution.band j z,C.spectrum.resolution.band_smooth j z⟩):=by
  rw [hPos]
  let l:=g e
  let ff:=actualShapePush (P0.P l) f
  have hh (w:S.resolution.smooth):
      P0.action.transform l ((originalU06RNFullRegister851 (M i) f).act w)=
        (originalU06RNFullRegister851 (M (a l i)) ff).act (P0.action.transform l w):=by
    simp only [originalU06RNFullRegister_act851,←hM]
    exact hLor l i f hf w
  exact originalRNSelectedLorentz851 P0.action T.action l D0 C.R C.mulClosed C.mulLaw
    C.addClosed C.smulClosed C.addLaw C.smulLaw C.cost
    (originalU06RNFullRegister851 (M i) f) (originalU06RNFullRegister851 (M (a l i)) ff)
    (originalU06RNFullRegister851 (N i) f) (originalU06RNFullRegister851 (N (a l i)) ff)
    (originalRNPhysicalReadBand851 Lpos S C.spectrum D0 C.R hOld)
    (originalRNPhysicalBasisFieldRead851 Lpos B M b C hRead F hM hLin i f)
    (originalRNPhysicalBasisFieldRead851 Lpos B M b C hRead F hM hLin (a l i) ff)
    (hW e) (originalU06RNFullSupport851 (M i) f) (originalU06RNFullSupport851 (N i) f) hh j z

include hW hLor hPos hMom in
theorem originalRNPhysicalBasisLorentzAll851 (i:ι) (f:SpaceTest)
 (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (l:L)
 (e:ℕ→I) (he:Tendsto (g ∘ e) atTop (𝓝 l)) (q:ℝ) (hq:0≤q)
 (hL:EnergyLipschitz (P0.G l) q)
 (hLa:∀ n,EnergyLipschitz (P0.G (g (e n))) q)
 (hCols:∀ k,Tendsto (fun n=>(originalU06RNFullRegister851 (M (a (g (e n)) i))
      (actualShapePush (P0.P (g (e n))) f)).cols k) atTop
     (𝓝 ((originalU06RNFullRegister851 (M (a l i)) (actualShapePush (P0.P l) f)).cols k)))
 (j:ℕ) (z:K):
    T.action.transform l (((R0).forward i f).act ⟨C.spectrum.resolution.band j z,C.spectrum.resolution.band_smooth j z⟩)=
      ((R0).forward (a l i) (actualShapePush (T.P l) f)).act
        (T.action.transform l ⟨C.spectrum.resolution.band j z,C.spectrum.resolution.band_smooth j z⟩):=by
  let ff:=fun l:L=>actualShapePush (P0.P l) f
  let D:=fun l:L=>(R0).forward (a l i) (ff l)
  have hC (k:ℕ):Tendsto (fun n=>(D (g (e n))).cols k) atTop (𝓝 ((D l).cols k)):=
    originalRNReadContinuity851 D0 C.R C.cost _ _ _ _
      (fun n=>originalRNPhysicalBasisFieldRead851 Lpos B M b C hRead F hM hLin (a (g (e n)) i) (ff (g (e n))) k)
      (originalRNPhysicalBasisFieldRead851 Lpos B M b C hRead F hM hLin (a l i) (ff l) k) (hCols k)
  have hL':EnergyLipschitz (T.action.momentum l) q:=by
    rw [T.sameG,hMom]
    exact hL
  have hLa' (n:ℕ):EnergyLipschitz (T.action.momentum (g (e n))) q:=by
    rw [T.sameG,hMom]
    exact hLa n
  rw [hPos]
  exact originalRNSelectedLorentzLimit851 T.action ((R0).forward i f) (D l) he
    (fun n=>D (g (e n))) hC hq hL' hLa' j z
    (fun n=>by simpa only [D,ff,hPos] using
      originalRNPhysicalBasisLorentzRegistered851 P0 g B M b C hRead F hM hLin T hPos a hW hLor i f hf (e n) j z)
#print axioms originalRNPhysicalBasisLorentzRegistered851
#print axioms originalRNPhysicalBasisLorentzAll851
end
end XuGap.NativeSchwartz
