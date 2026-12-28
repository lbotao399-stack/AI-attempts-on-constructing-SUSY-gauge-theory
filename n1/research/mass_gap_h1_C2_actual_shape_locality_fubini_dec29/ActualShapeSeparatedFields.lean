import XuGap.ActualShapeShiftLocal
import XuGap.ActualLocalTimeAveragePair
import XuGap.ActualUnitTimeFieldConstructed
import XuGap.TimeWord
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (idx:J→ι) (g:J→SpaceTest) (hg:∀ i,HasCompactSupport (⇑(g i):Momentum→ℂ))
 (y:J→Spatial) (b:ContDiffBump (0:ℝ)) {r:ℝ}
 (hR:∀ i,tsupport (g i)⊆closedBall 0 r)
 (hsep:∀ i j:J,i≠j→6*(r+b.rOut)<‖y i-y j‖)
 {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ i e,0≤e→∀ x,‖physicalPoint (X.fields.form (idx i)) e x‖≤K*(1+e)^d)
 (hL1:∀ i,∫ x,‖g i x‖≤1)
def actualShapeField (i:J):TimeField S.resolution.pieces d (K*3^d):=
  actualUnitTimeField_constructed (actualShapeAveragePointForm S (X.fields.form (idx i)) (g i))
    (actualShapeAveragePoint_translate _ _ (X.translate (idx i))) (y i) hK
    (fun e he x=>actualShapeAveragePoint_uniform _ _ (X.translate (idx i)) hK (hPoly i) (hL1 i) (e:=e) he x)
theorem actualShapeField_spectral (i:J):(actualShapeField X idx g y hK hPoly hL1 i).Spectral:=
  actualUnitTimeField_constructed_spectral _ (actualShapeAveragePoint_translate _ _ (X.translate (idx i))) _ hK _
include hg hR hsep in
theorem actualShapeField_pair (i j:J) (hij:i≠j) (f k:TimeTest)
    (hf:∀ t,b.rOut≤|t|→f t=0) (hk:∀ t,b.rOut≤|t|→k t=0):
    (actualShapeField X idx g y hK hPoly hL1 i).smear f*
      (actualShapeField X idx g y hK hPoly hL1 j).smear k=
      gradePhase (X.fields.parity (idx i)) (X.fields.parity (idx j)) •
        ((actualShapeField X idx g y hK hPoly hL1 j).smear k*
         (actualShapeField X idx g y hK hPoly hL1 i).smear f):=by
  let A (i:J):=actualCompactShapeEnd X (idx i) (g i) (y i)
  let A' (i:J):=actualCompactShapeEnd X (X.fields.conjugate (idx i)) (actualCompConjugated (g i)) (y i)
  let U (i:J) (t:ℝ):=S.shiftCore (t • axis 0) (A i)
  let U' (i:J) (t:ℝ):=S.shiftCore (t • axis 0) (A' i)
  have hA(i:J):ActualSeminormRegular S (A i):=actualCompactShapeEnd_regular X (idx i) (g i) (hg i) (y i)
  have hA' (i:J):ActualSeminormRegular S (A' i):=actualCompactShapeEnd_regular X _
    (actualCompConjugated (g i)) (actualConjugated_compact _ (hg i)) _
  have hCont (i:J) (v:S.resolution.smooth):Continuous (fun t:ℝ=>(U i t v:H)):=
    ((hA i).shift_cont S v).comp (by fun_prop)
  have hCont' (i:J) (v:S.resolution.smooth):Continuous (fun t:ℝ=>(U' i t v:H)):=
    ((hA' i).shift_cont S v).comp (by fun_prop)
  have hB (i:J) (v:S.resolution.smooth):∃ M:ℝ,0≤M∧∀ t,‖(U i t v:H)‖≤M:=by
    obtain ⟨q,C,hC,h⟩:=(hA i).shift_bound S
    exact ⟨C*S.resolution.pieces.p q v,by positivity,fun t=>h _ _⟩
  have hB' (i:J) (v:S.resolution.smooth):∃ M:ℝ,0≤M∧∀ t,‖(U' i t v:H)‖≤M:=by
    obtain ⟨q,C,hC,h⟩:=(hA' i).shift_bound S
    exact ⟨C*S.resolution.pieces.p q v,by positivity,fun t=>h _ _⟩
  exact actualLocalTimeAverage_pair _ _ (U i) (U' i) (U j) (U' j) f k _
    (actualShapeInner_H X (idx i) (g i) (hg i) (y i) f)
    (actualShapeInner_H X (idx j) (g j) (hg j) (y j) k)
    (actualShapeInner_integrable X (idx i) (g i) (hg i) (y i) f)
    (actualShapeInner_integrable X (idx j) (g j) (hg j) (y j) k)
    (actualShapeShift_adjoint X (idx i) (g i) (hg i) (y i))
    (actualShapeShift_adjoint X (idx j) (g j) (hg j) (y j))
    (hCont' i) (hCont' j) (hCont i) (hCont j) (hB' i) (hB' j) (hB i) (hB j)
    (fun t s ht hs=>actualShapeShift_pair X (idx i) (g i) (hg i) (y i)
      (idx j) (g j) (hg j) (y j) (hR i) (hR j) (hsep i j hij) t s
      (le_of_lt (lt_of_not_ge (fun h=>ht (hf t h)))) (le_of_lt (lt_of_not_ge (fun h=>hs (hk s h)))))
def actualShapeSeparatedFields:SeparatedFields J S.resolution.pieces d (K*3^d) b where
  field:=actualShapeField X idx g y hK hPoly hL1
  odd i:=X.fields.parity (idx i)
  spectral:=actualShapeField_spectral X idx g y hK hPoly hL1
  commute:=actualShapeField_pair X idx g hg y b hR hsep hK hPoly hL1
#print axioms XuGap.actualShapeField
#print axioms XuGap.actualShapeField_spectral
#print axioms XuGap.actualShapeField_pair
#print axioms XuGap.actualShapeSeparatedFields
end XuGap
