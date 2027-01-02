import ActualOldNativeFixedCountableShape432
import XuGap.ActualU1AdjointAlgebraU01
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}

def ActualOldNativePureScalarShape432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(g:I→SU2)(f:J→SU2):Prop :=
  ∀i j p,∃z:ℂ,A.coeff i j p=z • adMatrix (g i*(f j)⁻¹) ∧
    B.coeff i j (h.shape i j p)=z • (1:Mat3)

namespace ActualOldNativePureScalarShape432
theorem one [DecidableEq I](g:I→SU2):
    ActualOldNativePureScalarShape432
      (ActualOldNativeFixedCountableShape432.refl (ActualCountableColorPath.one (I := I) (Read := Read))) g g := by
  intro i j p
  by_cases h:i=j
  · subst j
    exact ⟨1,by simp [ActualCountableColorPath.one,adjoint_one],by simp [ActualCountableColorPath.one,ActualOldNativeFixedCountableShape432.refl]⟩
  · exact ⟨0,by simp [ActualCountableColorPath.one,h],by simp [ActualCountableColorPath.one,h,ActualOldNativeFixedCountableShape432.refl]⟩

theorem mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    {g:I→SU2}{f:J→SU2}{v:K→SU2}
    (ha:ActualOldNativePureScalarShape432 hA g f)(hb:ActualOldNativePureScalarShape432 hB f v):
    ActualOldNativePureScalarShape432 (hA.mul hB) g v :=by
  rintro i k ⟨j,p,q⟩
  obtain ⟨a,ha1,ha2⟩:=ha i j p
  obtain ⟨b,hb1,hb2⟩:=hb j k q
  refine ⟨a*b,?_,?_⟩
  · change A.coeff i j p*B.coeff j k q=_
    rw [ha1,hb1,smul_mul_smul_comm,←adjoint_mul]
    congr 2
    group
  · change A'.coeff i j (hA.shape i j p)*B'.coeff j k (hB.shape j k q)=_
    rw [ha2,hb2,smul_mul_smul_comm,mul_one]
theorem add {A A' B B':ActualCountableColorPath I J Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    {g:I→SU2}{f:J→SU2}(ha:ActualOldNativePureScalarShape432 hA g f)(hb:ActualOldNativePureScalarShape432 hB g f):
    ActualOldNativePureScalarShape432 (hA.add hB) g f:=by
  intro i j p
  cases p with
  | inl p=>exact ha i j p
  | inr p=>exact hb i j p
theorem scale {A B:ActualCountableColorPath I J Read}
    {h:ActualOldNativeFixedCountableShape432 A B}{g:I→SU2}{f:J→SU2}
    (ha:ActualOldNativePureScalarShape432 h g f)(z:ℂ):
    ActualOldNativePureScalarShape432 (h.scale z z) g f:=by
  intro i j p
  obtain ⟨a,ha1,ha2⟩:=ha i j p
  exact ⟨z*a,by change z • A.coeff i j p=_;rw [ha1,smul_smul],
    by change z • B.coeff i j (h.shape i j p)=_;rw [ha2,smul_smul]⟩
theorem pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}
    {h:ActualOldNativeFixedCountableShape432 A B}{g:I→SU2}
    (ha:ActualOldNativePureScalarShape432 h g g):
    ∀k,ActualOldNativePureScalarShape432 (h.pow k) g g
  | 0=>one g
  | k+1=>ha.mul (pow ha k)
theorem series (c:ℕ→ℂ){A B:ℕ→ActualCountableColorPath I J Read}
    {h:∀k,ActualOldNativeFixedCountableShape432 (A k) (B k)}
    {g:I→SU2}{f:J→SU2}(ha:∀k,ActualOldNativePureScalarShape432 (h k) g f):
    ActualOldNativePureScalarShape432 (ActualOldNativeFixedCountableShape432.series c c h) g f:=by
  rintro i j ⟨k,p⟩
  exact (ha k).scale (c k) i j p

end ActualOldNativePureScalarShape432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativePureScalarShape432.mul
#print axioms Step17Source.Occupied.Marked.ActualOldNativePureScalarShape432.pow
#print axioms Step17Source.Occupied.Marked.ActualOldNativePureScalarShape432.series
