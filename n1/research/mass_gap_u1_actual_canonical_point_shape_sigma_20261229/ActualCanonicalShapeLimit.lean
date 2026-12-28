import XuGap.ActualOriginalShapeLimit
import XuGap.ActualCanonicalSeparatedFamily
noncomputable section
open MeasureTheory Filter Topology Set Metric Real
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (idx:J→ι) (y:J→Spatial) (b:ContDiffBump (0:ℝ))
 (g:ℕ→J→SpaceTest) (e:ℕ→ℝ) {r:ℝ} (hr:0≤r)
 (he:∀ n,0≤e n) (ht:Tendsto e atTop (𝓝 0))
 (hR:∀ n,e n≤r)
 (hS:∀ n i,tsupport (g n i)⊆closedBall 0 (e n))
 (hg:∀ n i,HasCompactSupport (⇑(g n i):Momentum→ℂ))
 (hMass:∀ n i,∫ x,g n i x=1) (hL1:∀ n i,∫ x,‖g n i x‖≤1)
 (hsep:∀ i j:J,i≠j→6*(r+b.rOut)<‖y i-y j‖)
 (hsep0:∀ i j:J,i≠j→6*b.rOut<‖y i-y j‖)
 {d:ℕ} {K:ℝ} (hK:0≤K)
 (hPoly:∀ i u,0≤u→∀ x,‖physicalPoint (X.fields.form (idx i)) u x‖≤K*(1+u)^d)
 (l:List J) (hl:l.Nodup)
 (W:ActualCanonicalSeparatedFamily S (actualOriginalUnitSeparatedFields X idx y b hsep0 hK hPoly) l)
include hr he ht hR hS hg hMass hL1 hsep hl in
theorem actualCanonicalShapeLimit (n:ℕ):
    ∃ U:ℕ→H→L[ℂ]H,
      (∀ m v,U m v=S.resolution.pieces.read (n+1)
        ((l.map fun i=>actualCompactShapeEnd X (idx i) (g m i) (y i)).prod
          ((S.resolution.input (n+1)).includeBand v)))∧
      Tendsto U atTop (𝓝 (W.U n)):=by
  obtain ⟨V,U,hV,hU,hlim⟩:=actualOriginalShapeLimit X idx y b g e hr he ht hR hS hg hMass hL1 hsep
    hK hPoly l hl ((S.resolution.input (n+1)))
  have hV':(actualOriginalUnitSeparatedFields X idx y b hsep0 hK hPoly).AtTimeZero l
      ((S.resolution.input (n+1))) V:=hV
  have hv:=((actualOriginalUnitSeparatedFields X idx y b hsep0 hK hPoly).zero_unique hV' (W.limit n))
  exact ⟨U,hU,by rwa [←hv]⟩
#print axioms XuGap.actualCanonicalShapeLimit
end XuGap
