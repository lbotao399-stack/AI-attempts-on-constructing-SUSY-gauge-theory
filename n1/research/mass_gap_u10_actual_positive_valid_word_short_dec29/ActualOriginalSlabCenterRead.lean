import XuGap.OriginalU10SlabPhysicalRead851
import XuGap.OriginalU06ActualPVMHeat851
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H ι Λ X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [MeasurableSpace Λ] [MeasurableSpace X] {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 (i:ι) (μ:Measure X) (f:X→ℂ) (l r d:X→ℝ) (y:X→Momentum)
 (hl:∀ x,0≤l x) (hr:∀ x,0<r x) (hd:∀ x,0≤d x)
 (O:H→L[ℂ]H)
 (hRead:∀ u v:H,⟪u,O v⟫_ℂ=
   ∫ x,f x*⟪u,originalU10SlabPointKernel851 (M i) (l x) (r x) (d x) (y x) v⟫_ℂ ∂μ)
include hM hDense hGround hTrans P hl hr hd hRead in
/-- The literal original bounded positive-time slab commutes with
the *constructed* common central projection, from actual heat-family
center commutation, true translation/heat and its physical scalar read.
No extra central-commuting slab hypothesis in Eq14. -/
theorem actualOriginalSlabCenterRead (A:Set Λ) (hA:MeasurableSet A):
    Commute (p A) O:=by
  let hAtom:=actualCommonGraph_atomCovariant hTrans
  have hU:=actualCommonGraph_U F hDense hGround hAtom (p A) (P.graph A hA)
  have hMtx(x:X):Commute (p A) (originalU10SlabPointKernel851 (M i) (l x) (r x) (d x) (y x)):=by
    unfold originalU10SlabPointKernel851
    have hL:=actualSectorsReadComm S (p A) hU (originalWordHeatBounded851 (hl x))
    have hR:=actualSectorsReadComm S (p A) hU (originalWordHeatBounded851 (hd x))
    have hy:Commute (p A) (S.move (y x)):=hU _
    have hy':Commute (p A) (S.move (-y x)):=hU _
    have hm:=originalU06ActualPVMHeat851 F M hM hDense hGround hTrans p P A hA i (hr x)
    exact (((hL.mul_right hy).mul_right hm).mul_right hy').mul_right hR
  show p A*O=O*p A
  ext v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,p A (O v)⟫_ℂ=⟪u,O (p A v)⟫_ℂ
  have hAdj (a b:H):⟪p A a,b⟫_ℂ=⟪a,p A b⟫_ℂ:=by
    rw [←ContinuousLinearMap.adjoint_inner_right,P.adjoint A hA]
  rw [←hAdj,hRead,hRead]
  apply integral_congr_ae
  filter_upwards [] with x
  have he:=congrArg (fun Q:H→L[ℂ]H=>Q v) (hMtx x).eq
  simp only [ContinuousLinearMap.mul_apply] at he
  rw [hAdj,he]
#print axioms actualOriginalSlabCenterRead
end XuGap.NativeSchwartz
