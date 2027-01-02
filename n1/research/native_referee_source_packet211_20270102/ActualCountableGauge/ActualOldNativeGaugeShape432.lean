import ActualOldNativeFixedCountableShape432
import XuGap.ActualU1AdjointAlgebraU01
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}

def ActualOldNativeGaugeShape432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(g:I→SU2)(f:J→SU2):Prop:=
  ∀i j p,A.coeff i j p=adMatrix (g i)*B.coeff i j (h.shape i j p)*adMatrix ((f j)⁻¹)

namespace ActualOldNativeGaugeShape432
theorem one [DecidableEq I](g:I→SU2):
    ActualOldNativeGaugeShape432 (ActualOldNativeFixedCountableShape432.refl (ActualCountableColorPath.one :ActualCountableColorPath I I Read)) g g:=by
  intro i j p
  by_cases h:i=j
  · subst j
    simp only [ActualCountableColorPath.one,if_true]
    rw [mul_one,←adjoint_mul,mul_inv_cancel,adjoint_one]
  · simp [ActualCountableColorPath.one,h,ActualOldNativeFixedCountableShape432.refl]
theorem mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    {g:I→SU2}{f:J→SU2}{v:K→SU2}
    (ha:ActualOldNativeGaugeShape432 hA g f)(hb:ActualOldNativeGaugeShape432 hB f v):
    ActualOldNativeGaugeShape432 (hA.mul hB) g v:=by
  rintro i k ⟨j,p,q⟩
  change A.coeff i j p*B.coeff j k q=adMatrix (g i)*(A'.coeff i j (hA.shape i j p)*B'.coeff j k (hB.shape j k q))*adMatrix ((v k)⁻¹)
  rw [ha,hb]
  have he:adMatrix ((f j)⁻¹)*adMatrix (f j)=1:=by rw [←adjoint_mul,inv_mul_cancel,adjoint_one]
  calc
    _=adMatrix (g i)*A'.coeff i j (hA.shape i j p)*
      (adMatrix ((f j)⁻¹)*adMatrix (f j))*B'.coeff j k (hB.shape j k q)*adMatrix ((v k)⁻¹):=by noncomm_ring
    _=_:=by rw [he,mul_one];noncomm_ring
theorem add {A A' B B':ActualCountableColorPath I J Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    {g:I→SU2}{f:J→SU2}(ha:ActualOldNativeGaugeShape432 hA g f)(hb:ActualOldNativeGaugeShape432 hB g f):
    ActualOldNativeGaugeShape432 (hA.add hB) g f:=by
  intro i j p
  cases p with
  | inl p=>exact ha i j p
  | inr p=>exact hb i j p
theorem scale {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    {g:I→SU2}{f:J→SU2}(ha:ActualOldNativeGaugeShape432 h g f)(z:ℂ):
    ActualOldNativeGaugeShape432 (h.scale z z) g f:=by
  intro i j p
  change z • A.coeff i j p=adMatrix (g i)*(z • B.coeff i j (h.shape i j p))*adMatrix ((f j)⁻¹)
  rw [ha,mul_smul_comm,smul_mul_assoc]
theorem adj {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    {g:I→SU2}{f:J→SU2}(ha:ActualOldNativeGaugeShape432 h g f):
    ActualOldNativeGaugeShape432 h.adj f g:=by
  intro j i p
  change (A.coeff i j p)ᴴ=adMatrix (f j)*(B.coeff i j (h.shape i j p))ᴴ*adMatrix ((g i)⁻¹)
  rw [ha,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  change star (adMatrix ((f j)⁻¹))*(star (B.coeff i j (h.shape i j p))*star (adMatrix (g i)))=_
  rw [←adjoint_inverse,←adjoint_inverse,inv_inv,mul_assoc]
  rfl
theorem pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}{h:ActualOldNativeFixedCountableShape432 A B}
    {g:I→SU2}(ha:ActualOldNativeGaugeShape432 h g g):
    ∀k,ActualOldNativeGaugeShape432 (h.pow k) g g
  | 0=>one g
  | k+1=>ha.mul (pow ha k)
theorem series (c:ℕ→ℂ){A B:ℕ→ActualCountableColorPath I J Read}
    {h:∀k,ActualOldNativeFixedCountableShape432 (A k) (B k)}
    {g:I→SU2}{f:J→SU2}(ha:∀k,ActualOldNativeGaugeShape432 (h k) g f):
    ActualOldNativeGaugeShape432 (ActualOldNativeFixedCountableShape432.series c c h) g f:=by
  rintro i j ⟨k,p⟩
  exact (ha k).scale (c k) i j p
theorem diagonalTrace {A B:ActualCountableColorPath I I Read}{h:ActualOldNativeFixedCountableShape432 A B}
    {g:I→SU2}(ha:ActualOldNativeGaugeShape432 h g g)(i:I)(p:A.Path i i):
    (A.coeff i i p).trace=(B.coeff i i (h.shape i i p)).trace:=by
  rw [ha,Matrix.trace_mul_comm,←mul_assoc,←adjoint_mul,inv_mul_cancel,adjoint_one,one_mul]
end ActualOldNativeGaugeShape432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeGaugeShape432.diagonalTrace
