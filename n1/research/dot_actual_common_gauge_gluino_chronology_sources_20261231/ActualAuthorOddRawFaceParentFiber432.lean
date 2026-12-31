import ActualAuthorRatioParentFiber432
import YM.CF.Cubes.Refine
import YM.Lattice.Faces

/-! Actual odd-node hard projection parent and exact face-root
fiber count. This is a separate factor 2^4 for the raw-to-retained
hard projection, not ordinary author raw-to-raw ratio L^4. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Cube
open YM.Lattice

def actualAuthorOddRawParent432 (N : Side) (x : Site (More N)) : Site N :=
  (assembly N).parent (x-1)

def actualAuthorOddRawParentShiftFiber432 (N : Side) (o : Site N) :
    {x : Site (More N)//actualAuthorOddRawParent432 N x=o} ≃
      {x : Site (More N)//(assembly N).parent x=o} where
  toFun x := ⟨x.val-1,x.property⟩
  invFun x := ⟨x.val+1,by simpa [actualAuthorOddRawParent432] using x.property⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val 1)
  right_inv x := Subtype.ext (add_sub_cancel_right x.val 1)

theorem actualAuthorOddRawParentCard432 (N : Side) (o : Site N) :
    Fintype.card {x : Site (More N)//actualAuthorOddRawParent432 N x=o}=16 := by
  rw [Fintype.card_congr (actualAuthorOddRawParentShiftFiber432 N o),
    actualAuthorRatioParentFiberCard432 (assembly N) o]
  rfl

def actualAuthorOddRawFaceParent432 (N : Side) (p : Face (Per (More N))) : Site N :=
  actualAuthorOddRawParent432 N p.1

def actualAuthorOddRawFaceFiber432 (N : Side) (o : Site N) :
    {p : Face (Per (More N))//actualAuthorOddRawFaceParent432 N p=o} ≃
      {x : Site (More N)//actualAuthorOddRawParent432 N x=o} × PlaqAxes where
  toFun p := (⟨p.val.1,p.property⟩,p.val.2)
  invFun x := ⟨(x.1.val,x.2),x.1.property⟩
  left_inv p := by cases p; rfl
  right_inv x := by cases x; rfl

theorem actualAuthorOddRawFaceParentCard432 (N : Side) (o : Site N) :
    Fintype.card {p : Face (Per (More N))//actualAuthorOddRawFaceParent432 N p=o}=96 := by
  rw [Fintype.card_congr (actualAuthorOddRawFaceFiber432 N o),Fintype.card_prod,
    actualAuthorOddRawParentCard432 N o]
  have h : Fintype.card PlaqAxes = 6 := by decide
  rw [h]
  decide

end YM.CF.Cube
#print axioms YM.CF.Cube.actualAuthorOddRawParentCard432
#print axioms YM.CF.Cube.actualAuthorOddRawFaceParentCard432
