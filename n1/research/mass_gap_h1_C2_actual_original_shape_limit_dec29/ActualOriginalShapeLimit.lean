import XuGap.ActualOriginalUnitSeparatedFields
import XuGap.ActualShapeSeparatedFields
import XuGap.ActualShapeInnerLimit
import XuGap.ActualShapeOuterLimit
import XuGap.ActualSeparatedShapeLimit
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
 (hMass:∀ n i,∫ x,g n i x=1)
 (hL1:∀ n i,∫ x,‖g n i x‖≤1)
 (hsep:∀ i j:J,i≠j→6*(r+b.rOut)<‖y i-y j‖)
 {d:ℕ} {K:ℝ} (hK:0≤K)
 (hPoly:∀ i u,0≤u→∀ x,‖physicalPoint (X.fields.form (idx i)) u x‖≤K*(1+u)^d)
 (l:List J) (hl:l.Nodup) {n:ℕ} (a:EnergyInput S.resolution.pieces n)
include hr he ht hR hS hg hMass hL1 hsep hK hPoly hl in
theorem actualOriginalShapeLimit:
    ∃ V:H→L[ℂ]H,∃ U:ℕ→H→L[ℂ]H,
      (actualOriginalUnitSeparatedFields X idx y b (fun i j hij=>by have :=hsep i j hij;linarith)
        hK hPoly).AtTimeZero l a V ∧
      (∀ m v,U m v=S.resolution.pieces.read n
        ((l.map fun i=>actualCompactShapeEnd X (idx i) (g m i) (y i)).prod (a.includeBand v)))∧
      Tendsto U atTop (𝓝 V):=by
  let T:=actualOriginalUnitSeparatedFields X idx y b (fun i j hij=>by have :=hsep i j hij;linarith) hK hPoly
  let W (m:ℕ):=actualShapeSeparatedFields X idx (g m) (hg m) y b
    (fun i=> (hS m i).trans (closedBall_subset_closedBall (hR m))) hsep hK hPoly (hL1 m)
  obtain ⟨p,C,_,h⟩:=SeparatedFields.bound (E:=fun _:Unit=>S.resolution.pieces) (fun _=>T)
    (by positivity : 0≤K*3^d) l hl
  obtain ⟨V,_,hv⟩:=h () n a
  have hV:T.AtTimeZero l a V:=T.zero_of_tail l a V (C*(1+(n:ℝ))^p) hv
  obtain ⟨U,hU,hlim⟩:=actualSeparatedShapeLimit T W (fun m i=>actualCompactShapeEnd X (idx i) (g m i) (y i))
    (by positivity) (fun m i=>actualShapeInner_limit X (idx i) (g m i) (hg m i) (y i) n)
    (fun i K'=>actualShapeOuter_limit (X.fields.form (idx i)) (X.translate (idx i)) (y i)
      (timeDilate timeLow K') (fun m=>g m i) e he ht (fun m=>hMass m i) (fun m=>hL1 m i)
      (fun m z hz=>by have hh:=hS m i (subset_closure (show z∈Function.support ⇑(g m i) from hz))
                      simpa only [mem_closedBall,dist_zero_right] using hh))
      l hl a V hV
  exact ⟨V,U,hV,hU,hlim⟩
#print axioms XuGap.actualOriginalShapeLimit
end XuGap
