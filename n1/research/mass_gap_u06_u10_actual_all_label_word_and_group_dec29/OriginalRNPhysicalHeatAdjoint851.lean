import XuGap.OriginalRNPhysicalHeatBinding851
import XuGap.OriginalRNReadMultiplierNorm851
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
 (i j:ι)
 (hAdj:∀ t:ℚ,0<t→star ((M i).matrix t)=(M j).matrix t)
local notation "N" => originalRNPhysicalHeatBinding851 L B M C hRead
include hAdj in
theorem originalRNPhysicalHeatBinding_star851 (t:ℚ) (ht:0<t):
    star ((N i).matrix t)=(N j).matrix t := by
  have ha:=originalRNReadEq_star851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R C.starClosed C.starLaw
    (originalRNPhysicalHeatBinding_read851 L B M C hRead i t ht)
  rw [hAdj t ht] at ha
  obtain ⟨_,ha⟩:=ha
  obtain ⟨_,hb⟩:=originalRNPhysicalHeatBinding_read851 L B M C hRead j t ht
  exact ha.symm.trans hb
-- The extension is restored from the same rational star pair; no independent real-time adjoint.
include hAdj in
theorem originalRNPhysicalHeatBinding_adjoint851 {s:ℝ} (hs:0<s) (u w:K):
    ⟪u,(N j).matrix s w⟫_ℂ=conj ⟪w,(N i).matrix s u⟫_ℂ := by
  let t:=originalU06RatHeatTime851 s hs
  have ht:=originalU06RatHeatTime_spec851 s hs
  have h0:0<t:=by exact_mod_cast (show (0:ℝ)<(t:ℝ) by unfold t;linarith [ht.1])
  have hts:(t:ℝ)≤s:=ht.2.le
  have h1:0≤s-(t:ℝ):=sub_nonneg.mpr hts
  have hi:=(N i).compatibility t (s-(t:ℝ)) (by exact_mod_cast h0) h1
  have hj:=(N j).compatibility t (s-(t:ℝ)) (by exact_mod_cast h0) h1
  rw [show (t:ℝ)+(s-(t:ℝ))=s by ring] at hi hj
  rw [hi,hj]
  simp only [ContinuousLinearMap.mul_apply,originalU06HeatOp851]
  rw [←originalU06Heat_self851 (S:=C.spectrum) h1, ←originalU06Heat_self851 (S:=C.spectrum) h1]
  have ha:=originalRNPhysicalHeatBinding_star851 L B M C hRead i j hAdj t h0
  rw [←ha,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (𝕜:=ℂ) _ _).symm
#print axioms originalRNPhysicalHeatBinding_star851
#print axioms originalRNPhysicalHeatBinding_adjoint851
end
end XuGap.NativeSchwartz
