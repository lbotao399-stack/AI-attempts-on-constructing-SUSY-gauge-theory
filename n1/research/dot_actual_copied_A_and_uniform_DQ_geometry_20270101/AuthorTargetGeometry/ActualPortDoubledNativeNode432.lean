import YM.CF.Cubes.Refine
/-! Exact author port node equals the doubled target fine-site formula
2x+1, with the true target native torus period N*2. -/
namespace Paper
open YM YM.Lattice
noncomputable section
set_option maxHeartbeats 250000
theorem actualPortDoubledNativeNode432 {N:ℕ+}(x:Site N):
    YM.CF.Cube.node x =
      (fun i=>((2*(x i).val+1:ℕ):ZMod (N*2:ℕ+).val)):=by
  let z:Cover:=fun i=>(x i).val
  have hz:wrap N z=x:=by
    funext i
    change (((x i).val:ℤ):ZMod N.val)=x i
    simp
  have he:(YM.CF.Cube.assembly N).embed x=
      wrap (N*2) (2 • z):=by
    rw [←hz,Ratio.embed_wrap]
    rfl
  rw [YM.CF.Cube.node]
  change (YM.CF.Cube.assembly N).embed x+1=_
  rw [he]
  funext i
  change ((2 • z : Cover) i:ZMod (N*2:ℕ+).val)+1=
    ((2*(x i).val+1:ℕ):ZMod (N*2:ℕ+).val)
  change (((2:ℤ)*(x i).val:ℤ):ZMod (N*2:ℕ+).val)+1=
    ((2*(x i).val+1:ℕ):ZMod (N*2:ℕ+).val)
  rw [show (2:ℤ)*(x i).val=((2*(x i).val:ℕ):ℤ) by norm_cast]
  simp only [Int.cast_natCast,Nat.cast_add,Nat.cast_one]
end
end Paper
#print axioms Paper.actualPortDoubledNativeNode432
