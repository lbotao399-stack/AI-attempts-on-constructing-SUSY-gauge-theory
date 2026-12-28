import XuGap.ActualNativeHalfOverlapComparator
import XuGap.NativeReflectedTransportedBand947
namespace XuGap.NativeActualFieldFlatten947
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeQColor
open XuGap.MagneticSpin947
open XuGap.NativeReflectedGrid947
open XuGap.ActualNativeTorusWeight

/-- Literal raw finite physical field flattening in the same site
and color×spin order as the native sign/half-overlap matrices. -/
def flattenField {n:ℕ} (v:Grid n→SC):FullIndex n→ℂ:=
  fun a=>v a.1 a.2.1 a.2.2

def unflattenField {n:ℕ} (v:FullIndex n→ℂ):Grid n→SC:=
  fun x=>(WithLp.equiv 2 (Fin 3→XuGap.MagneticSpin947.Spin)).symm
    (fun i=>(WithLp.equiv 2 (Fin 4→ℂ)).symm (fun j=>v (x,i,j)))

theorem flattenField_inverse {n:ℕ} (v:Grid n→SC):
    unflattenField (flattenField v)=v:=by
  funext x
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rfl

theorem unflattenField_inverse {n:ℕ} (v:FullIndex n→ℂ):
    flattenField (unflattenField v)=v:=by
  funext a
  rcases a with ⟨x,i,j⟩
  rfl

theorem flattenField_mass {n:ℕ} [NeZero n] (v:Grid n→SC):
    (∑ a:FullIndex n,‖flattenField v a‖^2)=∑ x:Grid n,‖v x‖^2:=by
  simp only [Fintype.sum_prod_type,flattenField]
  simp_rw [PiLp.norm_sq_eq_of_L2]

/-- Exact finite component action of the true full spin-color block
operator; no volume factor in raw ℓ² flattening. -/
theorem block_entry_apply (A:COp) (v:SC) (a:CIndex):
    (∑ j:CIndex,colorEntry A a j*v j.1 j.2)=⟪colorBasis a,A v⟫_ℂ:=by
  calc
    _=∑ j:CIndex,(v j.1 j.2)*colorEntry A a j:=Finset.sum_congr rfl (fun j _=>mul_comm _ _)
    _=⟪colorBasis a,A (∑ j:CIndex,(v j.1 j.2) • colorBasis j)⟫_ℂ:=by
      rw [map_sum,inner_sum]
      simp [colorEntry,inner_smul_right]
    _=_:=by rw [colorBasis_expansion]

theorem flatten_block_apply {n:ℕ} [NeZero n]
    (A : XuGap.ActualNativeTorusWeight.Site n → XuGap.ActualNativeTorusWeight.Site n → XuGap.ActualNativeQColor.COp) (v : XuGap.ActualNativeTorusWeight.Site n → XuGap.ActualNativeQColor.SC) (a : XuGap.ActualNativePhysicalSignMatrix.FullIndex n) :
    (flatten A).mulVec (flattenField v) a=
      flattenField (fun x=>∑ y:Grid n,A x y (v y)) a:=by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  change (∑ y:Grid n,∑ j:CIndex,colorEntry (A a.1 y) a.2 j*v y j.1 j.2)=
      (∑ y:Grid n,A a.1 y (v y)) a.2.1 a.2.2
  simp_rw [block_entry_apply]
  rw [←inner_sum,colorBasis_inner]

end
end XuGap.NativeActualFieldFlatten947
#print axioms XuGap.NativeActualFieldFlatten947.flattenField_inverse
#print axioms XuGap.NativeActualFieldFlatten947.unflattenField_inverse
#print axioms XuGap.NativeActualFieldFlatten947.flattenField_mass
#print axioms XuGap.NativeActualFieldFlatten947.block_entry_apply
#print axioms XuGap.NativeActualFieldFlatten947.flatten_block_apply
