import XuGap.OriginalU10PhysicalShortLabels851
import XuGap.OriginalU10ValidWordGeometry851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
theorem originalU10FreeBumpMarginHalf851 (b:ContDiffBump actualFreeOddCenter)
    (hb:tsupport (b.normed MeasureTheory.volume)⊆actualFreeOddHalfBall):
    ∃ δ:ℝ,0<δ ∧ δ≤1/2 ∧ ∀ x, b.normed MeasureTheory.volume x ≠ 0 → δ≤x 0 ∧ δ ≤ 1 - x 0:=by
  obtain ⟨δ,hδ,h⟩:=originalU10FreeBumpMargin851 b hb
  exact ⟨min δ (1/2),lt_min hδ (by norm_num),min_le_right _ _,
    fun x hx=>⟨(min_le_left _ _).trans (h x hx).1,(min_le_left _ _).trans (h x hx).2⟩⟩

variable {ι:Type}
def OriginalU10PhysicalLabel851.supportTime (A:OriginalU10PhysicalLabel851 ι):Prop:=
  ∀ x,A.profile x ≠ 0 → A.lo≤x 0 ∧ x 0≤A.hi
theorem originalU10PhysicalLabelShift_support851 (A:OriginalU10PhysicalLabel851 ι)
    (h:A.supportTime)(t:ℝ):(originalU10PhysicalLabelShift851 t A).supportTime:=by
  intro x hx
  have hh:=h (x-originalU10TimeVector851 t) hx
  simp [originalU10TimeVector851,EuclideanSpace.single_apply,PiLp.sub_apply] at hh
  change A.lo+t≤x 0∧x 0≤A.hi+t
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
theorem originalU10PhysicalLabelReflect_support851 (c:ι→ι)(A:OriginalU10PhysicalLabel851 ι)
    (h:A.supportTime):(originalU10PhysicalLabelReflect851 c A).supportTime:=by
  intro x hx
  have hR:A.profile (originalU10TimeReflection851 x)≠0:=by
    intro he;exact hx (by simp [originalU10PhysicalLabelReflect851,he])
  have hh:=h (originalU10TimeReflection851 x) hR
  simp [originalU10TimeReflection851,originalU10TimeVector851,EuclideanSpace.single_apply,PiLp.sub_apply] at hh
  change -A.hi≤x 0∧x 0≤ -A.lo
  exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
variable (c:ι→ι)(hc:Function.Involutive c)
 (label:ℕ→ι) (scale:ℕ→ℝ)(ha:∀ q,0<scale q)
 (z:ℕ→Momentum) (hz:∀ q,z q 0=0)
 (b:ContDiffBump actualFreeOddCenter) (δ:ℝ)(hδ:0<δ)
 (hm:∀ x,b.normed volume x ≠ 0 → δ≤x 0 ∧ δ ≤ 1 - x 0)
def originalU10PhysicalBaseLabel851 (q:ℕ):OriginalU10PhysicalLabel851 ι where
  field:=label q
  profile:=originalU10PhysicalBump851 b (scale q) (z q)
  lo:=scale q*δ
  hi:=scale q-scale q*δ
include ha hz hm in
theorem originalU10PhysicalBase_support851 (q:ℕ):
    (originalU10PhysicalBaseLabel851 label scale z b δ q).supportTime:=by
  intro x hx
  have hh:=originalU10PhysicalBump_margin851 b (scale q) (ha q) (z q) δ hm (hz q) x hx
  exact ⟨hh.1,by change x 0≤scale q-scale q*δ;linarith [hh.2]⟩
variable (hδUpper:δ ≤ 1/2)
include ha hδ hδUpper hc in
/-- Actual ordered raw chart for the literal normalized dilated original
odd short profile and conjugate physical field label. All support,
shift and reflect operations explicit; no invented normalized atom. -/
def originalU10PhysicalValidChart851:OriginalU10ValidWordChart851 (OriginalU10PhysicalLabel851 ι):=
  originalU10TimedChart851 OriginalU10PhysicalLabel851.lo OriginalU10PhysicalLabel851.hi
    originalU10PhysicalLabelShift851 (fun _ _=>rfl) (fun _ _=>rfl)
    scale (fun q=>(ha q).le) 1 zero_le_one
    (originalU10PhysicalNormAtom851 c scale (originalU10PhysicalBaseLabel851 label scale z b δ))
    (originalU10PhysicalNormShift851 c scale (originalU10PhysicalBaseLabel851 label scale z b δ))
    (by
      intro q
      simp [originalU10PhysicalNormAtom851,originalU10PhysicalLabelShift851,originalU10PhysicalBaseLabel851]
      have hp:=mul_pos (ha q) hδ
      have hq:=mul_le_mul_of_nonneg_left hδUpper (ha q).le
      exact ⟨hp,by linarith,by linarith⟩)
    (by
      intro q
      simp [originalU10PhysicalNormAtom851,originalU10PhysicalLabelShift851,
        originalU10PhysicalLabelReflect851,originalU10PhysicalBaseLabel851]
      have hp:=mul_pos (ha q) hδ
      have hq:=mul_le_mul_of_nonneg_left hδUpper (ha q).le
      exact ⟨by linarith,by linarith,by linarith⟩)
    (originalU10PhysicalLabelReflect851 c)
    (originalU10PhysicalNormReflect851 c scale (originalU10PhysicalBaseLabel851 label scale z b δ) hc)
#print axioms originalU10PhysicalBase_support851
#print axioms originalU10PhysicalValidChart851
end
end XuGap.NativeSchwartz
