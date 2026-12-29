import XuGap.OriginalRNPhysicalFieldRead851
import XuGap.OriginalRNPhysicalHeatAdjoint851
import XuGap.OriginalU06RNSelectedContinuum851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped CompactlySupported InnerProductSpace ComplexConjugate
variable {H K ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable ι] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ} (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B M)))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R (S.read (originalRNPhysicalCutFamily851 L n))
    (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (F:ContinuumFields S.resolution ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hAdj:∀ i (t:ℚ),0<t→star ((M i).matrix t)=(M (F.conjugate i)).matrix t)
local notation "N" => originalRNPhysicalHeatBinding851 L B M C hRead
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hRead
omit [Encodable ι] in
include hM in
theorem originalRNPhysicalOriginalLocal851 (i j:ι) (f g:SpaceTest)
 (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (hg:HasCompactSupport (⇑g:Momentum→ℂ))
 (ha:apart (tsupport f) (tsupport g)):
    (originalU06RNFullRegister851 (M i) f).act*(originalU06RNFullRegister851 (M j) g).act=
      actualRNFieldParityScalar (F.parity i && F.parity j)•
        ((originalU06RNFullRegister851 (M j) g).act*(originalU06RNFullRegister851 (M i) f).act):=by
  simp only [originalU06RNFullRegister_act851,←hM]
  have h:=F.localPair i j f g hf hg ha
  cases he:(F.parity i && F.parity j)
  · simpa [actualRNFieldParityScalar,he] using h
  · simp only [he,if_true] at h
    change (F.smear i f).act * (F.smear j g).act = (-1:ℂ) • ((F.smear j g).act * (F.smear i f).act)
    rw [h]
    apply LinearMap.ext
    intro v
    rw [LinearMap.neg_apply, LinearMap.smul_apply, neg_one_smul]
/-- Same original F and same all-source selected closure C yield actual continuum register.
No independent selected point fields, adjoints or locality. -/
def originalRNPhysicalContinuum851:ActualRNContinuumRegister (R:=C.spectrum.resolution) ι:=
  originalU06RNSelectedContinuum851 M N (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R C.mulClosed C.mulLaw
    C.addClosed C.smulClosed C.addLaw C.smulLaw C.cost
    (originalRNPhysicalReadBand851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hOld)
    (fun i f _ k=>originalRNPhysicalFieldRead851 L B M C hRead i f k)
    F.parity F.conjugate F.involutive F.same
    (fun i _ ht u w=>originalRNPhysicalHeatBinding_adjoint851 L B M C hRead i (F.conjugate i) (hAdj i) ht u w)
    (originalRNPhysicalOriginalLocal851 M F hM)
#print axioms originalRNPhysicalOriginalLocal851
#print axioms originalRNPhysicalContinuum851
end
end XuGap.NativeSchwartz
