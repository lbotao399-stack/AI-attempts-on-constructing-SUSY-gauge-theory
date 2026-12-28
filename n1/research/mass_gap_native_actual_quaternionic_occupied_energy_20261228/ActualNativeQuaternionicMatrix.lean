import XuGap.ActualNativePhysicalSignJ
import XuGap.ActualNativeSpectralReality
import XuGap.ActualNativeHalfOverlapComparator
namespace XuGap.ActualNativeQuaternionicMatrix
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeBandSpinReality XuGap.ActualNativeSpectralReality
open XuGap.ActualNativeHalfOverlapComparator
variable {I:Type*} [Fintype I] [DecidableEq I]

def jReal (J A:Matrix I I ℂ):Prop:=A*J=J*A.map star

theorem jReal_one (J:Matrix I I ℂ):jReal J 1:=by unfold jReal;rw [one_mul,mapStar_one,mul_one]

omit [DecidableEq I] in
theorem jReal_add (J A B:Matrix I I ℂ) (hA:jReal J A) (hB:jReal J B):jReal J (A+B):=by
  unfold jReal at *
  have he:(A+B).map star=A.map star+B.map star:=by ext i j; exact star_add _ _
  rw [add_mul,he,mul_add,hA,hB]

omit [DecidableEq I] in
theorem jReal_sub (J A B:Matrix I I ℂ) (hA:jReal J A) (hB:jReal J B):jReal J (A-B):=by
  unfold jReal at *
  have he:(A-B).map star=A.map star-B.map star:=by ext i j; exact star_sub _ _
  rw [sub_mul,he,mul_sub,hA,hB]

omit [DecidableEq I] in
theorem jReal_mul (J A B:Matrix I I ℂ) (hA:jReal J A) (hB:jReal J B):jReal J (A*B):=by
  unfold jReal at *
  rw [mul_assoc,hB,←mul_assoc A J,hA,mul_assoc,mapStar_mul]

omit [DecidableEq I] in
theorem jReal_real_smul (J A:Matrix I I ℂ) (c:ℝ) (hA:jReal J A):jReal J ((c:ℂ) • A):=by
  unfold jReal at *
  have he:(((c:ℂ) • A).map star)=(c:ℂ) • A.map star:=by
    ext i j
    change star ((c:ℂ)*A i j)=(c:ℂ)*star (A i j)
    simp [star_mul,Complex.star_def,mul_comm]
  rw [smul_mul_assoc,he,mul_smul_comm,hA]

omit [DecidableEq I] in
theorem jReal_adjoint (J A:Matrix I I ℂ) (hJ:Jᵀ= -J) (hA:jReal J A):jReal J Aᴴ:=by
  unfold jReal at *
  have hh:=congrArg Matrix.transpose hA
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hJ] at hh
  have h1:(A.map star)ᵀ=Aᴴ:=rfl
  have h2:(Aᴴ).map star=Aᵀ:=by ext i j;change star (star (A j i))=A j i;rw [star_star]
  rw [h1,neg_mul,mul_neg,neg_inj] at hh
  rw [h2]
  exact hh.symm

theorem jReal_inverse (J A B:Matrix I I ℂ) (hA:jReal J A)
    (hAB:A*B=1) (hBA:B*A=1):jReal J B:=by
  unfold jReal at *
  have he:A.map star*B.map star=1:=by rw [←mapStar_mul,hAB,mapStar_one]
  calc
    _=B*J*(A.map star*B.map star):=by rw [he,mul_one]
    _=B*(J*A.map star)*B.map star:=by noncomm_ring
    _=B*(A*J)*B.map star:=by rw [hA]
    _=(B*A)*J*B.map star:=by noncomm_ring
    _=_:=by rw [hBA,one_mul]

theorem nativeJ_transpose (n:ℕ) [NeZero n]: (jMatrix n)ᵀ= -jMatrix n:=by
  ext i j
  change (if jRev j=i then jSign j else 0)= -(if jRev i=j then jSign i else 0)
  by_cases h:jRev i=j
  · subst j
    rw [jRev_rev,if_pos rfl,if_pos rfl]
    change (spinSign (Fin.rev i.2.2):ℂ)= -(spinSign i.2.2:ℂ)
    rw [ActualNativeQOperatorReality.spinSign_rev,Complex.ofReal_neg]
  · have he:jRev j≠i:=by intro he;apply h;rw [←he,jRev_rev]
    simp [h,he]

end
end XuGap.ActualNativeQuaternionicMatrix
#print axioms XuGap.ActualNativeQuaternionicMatrix.jReal_one
#print axioms XuGap.ActualNativeQuaternionicMatrix.jReal_add
#print axioms XuGap.ActualNativeQuaternionicMatrix.jReal_sub
#print axioms XuGap.ActualNativeQuaternionicMatrix.jReal_mul
#print axioms XuGap.ActualNativeQuaternionicMatrix.jReal_real_smul
#print axioms XuGap.ActualNativeQuaternionicMatrix.jReal_adjoint
#print axioms XuGap.ActualNativeQuaternionicMatrix.jReal_inverse
#print axioms XuGap.ActualNativeQuaternionicMatrix.nativeJ_transpose
