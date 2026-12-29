import XuGap.OriginalU06ActualHeatCenter851
import XuGap.ActualCommonRNPhysicalPrimitive
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [MeasurableSpace Λ] {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 
include hM hDense hGround hTrans P in
theorem originalU06ActualPVMHeat851 (A:Set Λ) (hA:MeasurableSet A) (i:ι) {t:ℝ} (ht:0<t):
    Commute (p A) ((M i).matrix t) := by
  let hAtom:=actualCommonGraph_atomCovariant hTrans
  have hU:=actualCommonGraph_U F hDense hGround hAtom (p A) (P.graph A hA)
  have hBand (j:ℕ):Commute (p A) (S.resolution.band j):=
    actualSectorsReadComm S (p A) hU (slice_bounded j)
  have hHeat (s:ℝ) (hs:0<s):Commute (p A) (S.read (originalWordHeatSymbol851 s)):=
    actualSectorsReadComm S (p A) hU (originalWordHeatBounded851 hs.le)
  have hSelf (u v:H):⟪p A u,v⟫_ℂ=⟪u,p A v⟫_ℂ:=by
    rw [←ContinuousLinearMap.adjoint_inner_right,P.adjoint A hA]
  have hField (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (v:S.resolution.smooth):
    originalU06ActualSmear851 (M i) f (originalU06CenterCore851 (p A) hBand v)=
      originalU06CenterCore851 (p A) hBand (originalU06ActualSmear851 (M i) f v) := by
    let a:F.fields univ:=⟨F.smear i f,⟨i,f,hf,subset_univ _,rfl⟩⟩
    have h:=actualCommonGraph_atom F hDense hGround hAtom (p A) (P.graph A hA) a v
    apply Subtype.ext
    rw [←hM]
    exact h.symm
  exact originalU06CenterHeat851 (p A) hBand (M i) hSelf hField hHeat t ht

#print axioms originalU06ActualPVMHeat851
end
end XuGap.NativeSchwartz
