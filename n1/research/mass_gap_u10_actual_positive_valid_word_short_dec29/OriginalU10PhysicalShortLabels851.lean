import XuGap.OriginalU10ActualSlabProfile851
import XuGap.OriginalU10ValidWordSyntax851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace ComplexConjugate
/-- The actual Euclidean time displacement and reflection, distinct
from real-time spatial translation used by the physical point kernel. -/
def originalU10TimeVector851 (s:ℝ):Momentum:=EuclideanSpace.single (0:Fin 4) s
def originalU10TimeReflection851 (x:Momentum):Momentum:=
  x-originalU10TimeVector851 (2*x 0)
theorem originalU10TimeVector_add851 (s t:ℝ):
    originalU10TimeVector851 (s+t)=originalU10TimeVector851 s+originalU10TimeVector851 t:=by
  ext j
  simp only [originalU10TimeVector851,EuclideanSpace.single_apply,PiLp.add_apply]
  split <;> simp_all
theorem originalU10TimeVector_neg851 (s:ℝ):
    originalU10TimeVector851 (-s)= - originalU10TimeVector851 s:=by
  ext j
  simp only [originalU10TimeVector851,EuclideanSpace.single_apply,PiLp.neg_apply]
  split <;> simp_all
theorem originalU10TimeReflection_invol851 (x:Momentum):
    originalU10TimeReflection851 (originalU10TimeReflection851 x)=x:=by
  ext j
  simp only [originalU10TimeReflection851,originalU10TimeVector851,EuclideanSpace.single_apply,PiLp.sub_apply,if_true]
  split
  · rename_i h; subst j; ring
  · simp_all
theorem originalU10TimeReflection_shift851 (x:Momentum)(s:ℝ):
    originalU10TimeReflection851 (x-originalU10TimeVector851 (-s))=
      originalU10TimeReflection851 x-originalU10TimeVector851 s:=by
  ext j
  simp only [originalU10TimeReflection851,originalU10TimeVector851,EuclideanSpace.single_apply,PiLp.sub_apply,if_true]
  split
  · rename_i h; subst j; ring
  · simp_all

/-- Actual physical field label and its literal compact Schwinger profile,
with lower and upper original Euclidean support time bounds. The raw
valid-word geometry enforces positive chronology using these bounds. -/
@[ext] structure OriginalU10PhysicalLabel851 (ι:Type) where
  field : ι
  profile : Momentum→ℂ
  lo : ℝ
  hi : ℝ
variable {ι:Type} (c:ι→ι)
def originalU10PhysicalLabelShift851 (s:ℝ)(A:OriginalU10PhysicalLabel851 ι):OriginalU10PhysicalLabel851 ι where
  field:=A.field
  profile:=fun x=>A.profile (x-originalU10TimeVector851 s)
  lo:=A.lo+s
  hi:=A.hi+s
def originalU10PhysicalLabelReflect851 (A:OriginalU10PhysicalLabel851 ι):OriginalU10PhysicalLabel851 ι where
  field:=c A.field
  profile:=fun x=>conj (A.profile (originalU10TimeReflection851 x))
  lo:= -A.hi
  hi:= -A.lo
theorem originalU10PhysicalLabelShift_add851 (s t:ℝ)(A:OriginalU10PhysicalLabel851 ι):
    originalU10PhysicalLabelShift851 t (originalU10PhysicalLabelShift851 s A)=
      originalU10PhysicalLabelShift851 (s+t) A:=by
  ext x
  · rfl
  · simp [originalU10PhysicalLabelShift851,originalU10TimeVector_add851,sub_sub,add_comm]
  · simp [originalU10PhysicalLabelShift851];ring
  · simp [originalU10PhysicalLabelShift851];ring
theorem originalU10PhysicalLabelReflect_invol851 (hc:Function.Involutive c)(A:OriginalU10PhysicalLabel851 ι):
    originalU10PhysicalLabelReflect851 c (originalU10PhysicalLabelReflect851 c A)=A:=by
  ext x
  · exact hc _
  · simp [originalU10PhysicalLabelReflect851,originalU10TimeReflection_invol851]
  · simp [originalU10PhysicalLabelReflect851]
  · simp [originalU10PhysicalLabelReflect851]
theorem originalU10PhysicalLabelReflect_shift851 (s:ℝ)(A:OriginalU10PhysicalLabel851 ι):
    originalU10PhysicalLabelReflect851 c (originalU10PhysicalLabelShift851 s A)=
      originalU10PhysicalLabelShift851 (-s) (originalU10PhysicalLabelReflect851 c A):=by
  ext x
  · rfl
  · simp [originalU10PhysicalLabelReflect851,originalU10PhysicalLabelShift851,originalU10TimeReflection_shift851]
  · simp [originalU10PhysicalLabelReflect851,originalU10PhysicalLabelShift851];ring
  · simp [originalU10PhysicalLabelReflect851,originalU10PhysicalLabelShift851];ring
variable (scale:ℕ→ℝ) (base:ℕ→OriginalU10PhysicalLabel851 ι)
def originalU10PhysicalNormAtom851 (q:ℕ)(z:OriginalU10ShortAtom851):OriginalU10PhysicalLabel851 ι:=
  originalU10PhysicalLabelShift851 (z.shift*scale q)
    (if z.reflected then originalU10PhysicalLabelReflect851 c (base q) else base q)
/-- Exact normalized atom shift: true physical displacement T a_q, no
independent assumed normalized-label transport. -/
theorem originalU10PhysicalNormShift851 (q:ℕ)(T:ℝ)(z:OriginalU10ShortAtom851):
    originalU10PhysicalNormAtom851 c scale base q (originalU10ShortAtomShift851 T z)=
      originalU10PhysicalLabelShift851 (T*scale q) (originalU10PhysicalNormAtom851 c scale base q z):=by
  unfold originalU10PhysicalNormAtom851 originalU10ShortAtomShift851
  rw [originalU10PhysicalLabelShift_add851]
  congr 1; ring
theorem originalU10PhysicalNormReflect851 (hc:Function.Involutive c) (q:ℕ)(z:OriginalU10ShortAtom851):
    originalU10PhysicalLabelReflect851 c (originalU10PhysicalNormAtom851 c scale base q z)=
      originalU10PhysicalNormAtom851 c scale base q (originalU10ShortAtomReflect851 z):=by
  unfold originalU10PhysicalNormAtom851 originalU10ShortAtomReflect851
  rw [originalU10PhysicalLabelReflect_shift851,neg_mul]
  cases hz:z.reflected <;> simp [hz,originalU10PhysicalLabelReflect_invol851 c hc]
#print axioms originalU10PhysicalNormShift851
#print axioms originalU10PhysicalNormReflect851
end
end XuGap.NativeSchwartz
