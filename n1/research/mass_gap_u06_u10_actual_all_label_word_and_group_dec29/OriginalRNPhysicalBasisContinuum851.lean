import XuGap.OriginalRNPhysicalBasisField851
import XuGap.OriginalRNPhysicalActualContinuum851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped CompactlySupported InnerProductSpace ComplexConjugate BigOperators
variable {H K ι J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable J] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 L n)) (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (F:ContinuumFields S.resolution ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum D0 C.R hRead
local notation "N" => originalRNPhysicalBasisActualHeat851 L B M b C hRead F hM hLin

theorem originalRNPhysicalBasisAdjoint851 (i:ι) {s:ℝ} (hs:0<s) (u w:K):
    ⟪u,(N (F.conjugate i)).matrix s w⟫_ℂ=conj ⟪w,(N i).matrix s u⟫_ℂ:=by
  let t:=originalU06RatHeatTime851 s hs
  have ht:=originalU06RatHeatTime_spec851 s hs
  have h0:0<t:=by exact_mod_cast (show (0:ℝ)<(t:ℝ) by unfold t;linarith [ht.1])
  have hts:(t:ℝ)≤s:=ht.2.le
  have h1:0≤s-(t:ℝ):=sub_nonneg.mpr hts
  have hi:=(N i).compatibility t (s-(t:ℝ)) (by exact_mod_cast h0) h1
  have hj:=(N (F.conjugate i)).compatibility t (s-(t:ℝ)) (by exact_mod_cast h0) h1
  rw [show (t:ℝ)+(s-(t:ℝ))=s by ring] at hi hj
  rw [hi,hj]
  simp only [ContinuousLinearMap.mul_apply,originalU06HeatOp851]
  rw [←originalU06Heat_self851 (S:=C.spectrum) h1, ←originalU06Heat_self851 (S:=C.spectrum) h1]
  have hRead' (i:ι):OriginalRNReadEq851 D0 C.R ((M i).matrix t) ((N i).matrix t):=
    originalRNPhysicalBasisHeat_read851 L B M b C hRead
      (fun i t ht=>originalU06PhysicalBasisLinear851 F M b hM hLin i t (by exact_mod_cast ht)) i t h0
  have hStar:=originalRNReadEq_star851 D0 C.R C.starClosed C.starLaw (hRead' i)
  rw [originalU06PhysicalHeatAdjoint851 F M hM i t (by exact_mod_cast h0)] at hStar
  obtain ⟨_,hA⟩:=hStar
  obtain ⟨_,hB⟩:=hRead' (F.conjugate i)
  have ha:star ((N i).matrix t)=(N (F.conjugate i)).matrix t:=hA.symm.trans hB
  rw [←ha,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (𝕜:=ℂ) _ _).symm

/-- The full complex label family, with only countably many basis fields in the original roster. -/
def originalRNPhysicalBasisContinuum851:ActualRNContinuumRegister (R:=C.spectrum.resolution) ι:=
  originalU06RNSelectedContinuum851 M N D0 C.R C.mulClosed C.mulLaw
    C.addClosed C.smulClosed C.addLaw C.smulLaw C.cost
    (originalRNPhysicalReadBand851 L S C.spectrum D0 C.R hOld)
    (fun i f _ k=>originalRNPhysicalBasisFieldRead851 L B M b C hRead F hM hLin i f k)
    F.parity F.conjugate F.involutive F.same
    (fun i _ ht u w=>originalRNPhysicalBasisAdjoint851 L B M b C hRead F hM hLin i ht u w)
    (originalRNPhysicalOriginalLocal851 M F hM)

theorem originalRNPhysicalBasisTranslation851 (i:ι) (f:SpaceTest) (x:Momentum) (k:ℕ):
    C.spectrum.move x*((originalRNPhysicalBasisContinuum851 L B M b C hRead F hM hLin).forward i f).cols k=
      ((originalRNPhysicalBasisContinuum851 L B M b C hRead F hM hLin).forward i (actualTestShift x f)).cols k*C.spectrum.move x:=
  originalU06RNSelectedTranslation851 (N i) f x k
#print axioms originalRNPhysicalBasisAdjoint851
#print axioms originalRNPhysicalBasisContinuum851
#print axioms originalRNPhysicalBasisTranslation851
end
end XuGap.NativeSchwartz
