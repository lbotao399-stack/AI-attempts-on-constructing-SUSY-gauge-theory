import XuGap.ActualReadSmoothGraph
import XuGap.CoreShift
noncomputable section
open Filter Topology MeasureTheory Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
variable
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hAtom:∀ (y:Momentum) (A:F.fields univ),∃ B:F.fields univ,∀ v:S.resolution.smooth,
    S.translate y (A.val.act v)=B.val.act (S.translate y v))
include hGround hAtom in
theorem actualGenerated_translate (y:Momentum) (w:S.resolution.smooth) (hw:w∈F.generated):
    S.translate y w∈F.generated:=by
  have hWord (l:List (F.fields univ)):∃ q:List (F.fields univ),S.translate y (F.word l)=F.word q:=by
    induction l with
    | nil =>
      refine ⟨[],Subtype.ext ?_⟩
      change S.U (splitPosition y) F.vacuum=F.vacuum
      exact S.fixed_of_ground hGround _
    | cons A l ih =>
      obtain ⟨q,hq⟩:=ih
      obtain ⟨B,hB⟩:=hAtom y A
      refine ⟨B::q,?_⟩
      change S.translate y (A.val.act (F.word l))=B.val.act (F.word q)
      rw [hB,hq]
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩:=hx
    obtain ⟨q,hq⟩:=hWord l
    rw [hq]
    exact Submodule.subset_span ⟨q,rfl⟩
  | zero =>
    change S.moveCore y 0∈F.generated
    rw [map_zero]
    exact F.generated.zero_mem
  | add a b _ _ ha hb =>
    change S.moveCore y (a+b)∈F.generated
    rw [map_add]
    exact F.generated.add_mem ha hb
  | smul c a _ ha =>
    change S.moveCore y (c•a)∈F.generated
    rw [map_smul]
    exact F.generated.smul_mem c ha
include hGround hAtom in
theorem actualGenerated_timeWave (t:ℝ) (v:S.resolution.smooth) (hv:v∈F.generated):
    actualReadSmooth S (translationWave (t•coordinateAxis 0)) (translationWave_bounded _) v∈F.generated:=by
  have he:actualReadSmooth S (translationWave (t•coordinateAxis 0)) (translationWave_bounded _) v=
      S.translate (t•axis 0) v:=by
    apply Subtype.ext
    change S.read (translationWave (t•coordinateAxis 0)) v=S.U (splitPosition (t•axis 0)) v
    rw [axis_split]
    rfl
  rw [he]
  exact actualGenerated_translate F hGround hAtom _ _ hv
#print axioms XuGap.actualGenerated_translate
#print axioms XuGap.actualGenerated_timeWave
end XuGap
