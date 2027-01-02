import YM.CF.Continuum.Algebra
namespace YM.CF.Window
open Lattice Lat Cube
variable {c f:Side}(s:Axis)
lemma embed_nat_ax (H:Ratio c f)(x: Site c) : (H.embed x s).val=H.count.val*(x s).val:=by
 let y:Cover:=fun i=> (x i).val
 have hy: wrap c y=x:=funext fun i=> (by dsimp [wrap_here,y]; rw [Int.cast_natCast,ZMod.natCast_zmod_val]) -- tune dsimp
 let L:=H.count.val; have z : H.embed x s=(L : Per f)*(x s).val:=by
    rw [show H.embed x= _ from (congrArg H.embed hy.symm).trans (H.embed_wrap y)]; simp only [wrap_here, nsmul_eq_mul]; simp [y,L] -- tune
 rw [z,←Nat.cast_mul, ZMod.val_natCast_of_lt]; rw [H.exact_size,mul_comm c.val]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) H.count.property
end YM.CF.Window
#print axioms YM.CF.Window.embed_nat_ax
