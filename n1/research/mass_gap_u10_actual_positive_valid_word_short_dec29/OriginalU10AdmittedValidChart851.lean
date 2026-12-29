import XuGap.OriginalU10AdmittedProfile851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
variable {ι:Type}
 (c:ι→ι)(hc:Function.Involutive c)
 (label:ℕ→ι) (scale:ℕ→ℝ)(ha:∀ q,0<scale q)
 (z:ℕ→Momentum) (hz:∀ q,z q 0=0)
 (b:ContDiffBump actualFreeOddCenter) (δ:ℝ)(hδ:0<δ)(hδUpper:δ ≤ 1/2)
 (hm:∀ x,b.normed volume x ≠ 0 → δ≤x 0 ∧ δ ≤ 1 - x 0)
include ha hz hm in
theorem originalU10PhysicalBase_admitted851 (q:ℕ):
    (originalU10PhysicalBaseLabel851 label scale z b δ q).admitted:=by
  refine ⟨originalU10PhysicalBase_support851 label scale ha z hz b δ hm q,?_,
    originalU10PhysicalBump_compact851 b (scale q) (ha q) (z q)⟩
  change ContDiff ℝ ∞ (originalU10PhysicalBump851 b (scale q) (z q))
  unfold originalU10PhysicalBump851
  exact Complex.ofRealCLM.contDiff.comp ((b.contDiff_normed (μ:=volume) (n:=⊤)).comp
    ((contDiff_id.sub contDiff_const).const_smul _))
def originalU10ActualAdmittedBase851 (q:ℕ):OriginalU10AdmittedLabel851 ι:=
  ⟨originalU10PhysicalBaseLabel851 label scale z b δ q,
    originalU10PhysicalBase_admitted851 label scale ha z hz b δ hm q⟩

/-- Literal actual original normalized Short chart on admitted smooth
compact Schwinger labels with verified support intervals, retaining
physical field I_q and exact q dilation. Only positive chronological
words in these labels enter the raw OS carrier. -/
def originalU10ActualAdmittedChart851:OriginalU10ValidWordChart851 (OriginalU10AdmittedLabel851 ι):=
  originalU10TimedChart851 (fun A=>A.val.lo) (fun A=>A.val.hi)
    originalU10AdmittedShift851 (fun _ _=>rfl) (fun _ _=>rfl)
    scale (fun q=>(ha q).le) 1 zero_le_one
    (originalU10AdmittedNormAtom851 c scale (originalU10ActualAdmittedBase851 label scale ha z hz b δ hm))
    (originalU10AdmittedNormShift851 c scale (originalU10ActualAdmittedBase851 label scale ha z hz b δ hm))
    (by
      intro q
      simp [originalU10AdmittedNormAtom851,originalU10AdmittedShift851,originalU10ActualAdmittedBase851,
        originalU10PhysicalLabelShift851,originalU10PhysicalBaseLabel851]
      have hp:=mul_pos (ha q) hδ
      have hq:=mul_le_mul_of_nonneg_left hδUpper (ha q).le
      exact ⟨hp,by linarith,by linarith⟩)
    (by
      intro q
      simp [originalU10AdmittedNormAtom851,originalU10AdmittedShift851,originalU10AdmittedReflect851,
        originalU10ActualAdmittedBase851,originalU10PhysicalLabelShift851,
        originalU10PhysicalLabelReflect851,originalU10PhysicalBaseLabel851]
      have hp:=mul_pos (ha q) hδ
      have hq:=mul_le_mul_of_nonneg_left hδUpper (ha q).le
      exact ⟨by linarith,by linarith,by linarith⟩)
    (originalU10AdmittedReflect851 c)
    (originalU10AdmittedNormReflect851 c hc scale (originalU10ActualAdmittedBase851 label scale ha z hz b δ hm))
#print axioms originalU10PhysicalBase_admitted851
#print axioms originalU10ActualAdmittedChart851
end
end XuGap.NativeSchwartz
