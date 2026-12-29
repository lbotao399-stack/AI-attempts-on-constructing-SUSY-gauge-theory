import XuGap.ActualOriginalWordGraphStep
import XuGap.ActualOriginalCompactLabelSpan
noncomputable section
open Set Filter Topology
namespace XuGap.NativeSchwartz
variable {H ι J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (b:J→ι)
abbrev ActualPhysicalCompactTest:={f:SpaceTest // HasCompactSupport (⇑f:Momentum→ℂ)}
def actualOriginalBasisAtom (a:J×ActualPhysicalCompactTest):F.fields univ:=
  ⟨F.smear (b a.1) a.2.val,⟨b a.1,a.2.val,a.2.property,subset_univ _,rfl⟩⟩
def actualOriginalBasisWord (l:List (J×ActualPhysicalCompactTest)):S.resolution.smooth:=
  F.word (l.map (actualOriginalBasisAtom F b))
def actualOriginalBasisSpan:Submodule ℂ S.resolution.smooth:=
  Submodule.span ℂ (range (actualOriginalBasisWord F b))
theorem actualOriginalBasisAtom_stable (a:J×ActualPhysicalCompactTest) (v:S.resolution.smooth)
    (h:v∈actualOriginalBasisSpan F b):
    (actualOriginalBasisAtom F b a).val.act v∈actualOriginalBasisSpan F b:=by
  induction h using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨l,rfl⟩:=hx
    exact Submodule.subset_span ⟨a::l,rfl⟩
  | zero=>rw [map_zero];exact Submodule.zero_mem _
  | add x y hx hy h1 h2=>rw [map_add];exact Submodule.add_mem _ h1 h2
  | smul c x hx h1=>rw [map_smul];exact Submodule.smul_mem _ c h1
variable (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
include hM hLin in
theorem actualOriginalAllWord_basisSpan (l:List (F.fields univ)):
    F.word l∈actualOriginalBasisSpan F b:=by
  induction l with
  | nil=>exact Submodule.subset_span ⟨[],rfl⟩
  | cons a l ih=>
    obtain ⟨i,f,hf,_,ha⟩:=a.property
    obtain ⟨A,c,hc⟩:=actualOriginalCompactLabelSpan F M b hM hLin i f hf
    change a.val.act (F.word l)∈_
    rw [ha,hc]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
    exact actualOriginalBasisAtom_stable F b (j,⟨f,hf⟩) (F.word l) ih
include hM hLin in
theorem actualOriginalGenerated_basisSpan:F.generated≤actualOriginalBasisSpan F b:=by
  apply Submodule.span_le.2
  rintro x ⟨l,rfl⟩
  exact actualOriginalAllWord_basisSpan F b M hM hLin l
#print axioms actualOriginalBasisAtom_stable
#print axioms actualOriginalAllWord_basisSpan
#print axioms actualOriginalGenerated_basisSpan
end XuGap.NativeSchwartz
