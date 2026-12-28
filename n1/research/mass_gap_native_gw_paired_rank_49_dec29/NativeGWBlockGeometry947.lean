import XuGap.NativeGWActualProjection947
import XuGap.NativeGWIndex947
namespace XuGap.NativeGWBlockBinding947
noncomputable section
open scoped InnerProductSpace
open XuGap.NativeGWActualProjection947 XuGap.NativeGWIndex947
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def splitMap (P:Submodule ℂ E):E→ₗ[ℂ]P×Pᗮ:=
  P.orthogonalProjection.toLinearMap.prod Pᗮ.orthogonalProjection.toLinearMap
def joinMap (P:Submodule ℂ E):P×Pᗮ→ₗ[ℂ]E:=P.subtype.coprod Pᗮ.subtype

theorem join_split (P:Submodule ℂ E) (x:E):joinMap P (splitMap P x)=x:=by
  change (P.orthogonalProjection x:E)+(Pᗮ.orthogonalProjection x:E)=x
  exact P.orthogonalProjection_add_orthogonalProjection_orthogonal x

def splitOccupied (P F:Submodule ℂ E):P×Pᗮ→ₗ[ℂ]P×Pᗮ:=
  (splitMap P).comp (F.subtype.comp (F.orthogonalProjection.toLinearMap.comp (joinMap P)))

theorem splitOccupied_idempotent (P F:Submodule ℂ E) (v:P×Pᗮ):
    splitOccupied P F (splitOccupied P F v)=splitOccupied P F v:=by
  change splitMap P (F.orthogonalProjection (joinMap P (splitMap P (F.orthogonalProjection (joinMap P v)))):E)=_
  rw [join_split,F.orthogonalProjection_mem_subspace_eq_self]
  rfl
theorem blockA_occupied (P F:Submodule ℂ E) (u:P):
    blockA (splitOccupied P F) u=P.orthogonalProjection (F.orthogonalProjection (u:E):E):=by
  change P.orthogonalProjection (F.orthogonalProjection ((u:E)+(0:E)):E)=_
  rw [add_zero]
theorem blockD_occupied (P F:Submodule ℂ E) (u:Pᗮ):
    blockD (splitOccupied P F) u=Pᗮ.orthogonalProjection (F.orthogonalProjection (u:E):E):=by
  change Pᗮ.orthogonalProjection (F.orthogonalProjection ((0:E)+(u:E)):E)=_
  rw [zero_add]
theorem blockA_symmetric (P F:Submodule ℂ E):(blockA (splitOccupied P F)).IsSymmetric:=by
  intro u v
  rw [blockA_occupied,blockA_occupied,P.inner_orthogonalProjection_eq_of_mem_right,
    P.inner_orthogonalProjection_eq_of_mem_left,F.inner_orthogonalProjection_left_eq_right]

theorem nativeHalf_plus_norm (P F:Submodule ℂ E) (u:P):
    ‖nativeHalf P F (u:E)‖=‖(F.orthogonalProjection (u:E):E)‖:=by
  have h:nativeHalf P F (u:E)=P.reflection (F.orthogonalProjection (u:E):E):=by
    change (1/2:ℂ) • ((u:E)+P.reflection (F.reflection (u:E)))=_
    rw [F.reflection_apply]
    simp only [two_smul,map_sub,map_add]
    rw [P.reflection_mem_subspace_eq_self u.2]
    module
  rw [h,P.reflection.norm_map]
theorem nativeHalf_minus_norm (P F:Submodule ℂ E) (u:Pᗮ):
    ‖nativeHalf P F (u:E)‖=‖(Fᗮ.orthogonalProjection (u:E):E)‖:=by
  have h:nativeHalf P F (u:E)=-(P.reflection (Fᗮ.orthogonalProjection (u:E):E)):=by
    change (1/2:ℂ) • ((u:E)+P.reflection (F.reflection (u:E)))=_
    rw [F.reflection_apply,F.orthogonalProjection_orthogonal_val]
    simp only [two_smul,map_sub,map_add]
    rw [(reflection_neg_iff P (u:E)).mpr u.2]
    module
  rw [h,norm_neg,P.reflection.norm_map]

end
end XuGap.NativeGWBlockBinding947
#print axioms XuGap.NativeGWBlockBinding947.join_split
#print axioms XuGap.NativeGWBlockBinding947.splitOccupied_idempotent
#print axioms XuGap.NativeGWBlockBinding947.blockA_occupied
#print axioms XuGap.NativeGWBlockBinding947.blockD_occupied
#print axioms XuGap.NativeGWBlockBinding947.blockA_symmetric
#print axioms XuGap.NativeGWBlockBinding947.nativeHalf_plus_norm
#print axioms XuGap.NativeGWBlockBinding947.nativeHalf_minus_norm