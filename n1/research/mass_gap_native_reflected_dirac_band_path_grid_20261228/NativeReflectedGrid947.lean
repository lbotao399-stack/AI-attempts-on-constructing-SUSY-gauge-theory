import XuGap.NativeReflectedBandVector947
namespace XuGap.NativeReflectedGrid947
noncomputable section
open scoped BigOperators
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeReflectedBandVector947
abbrev Grid (n:ℕ):=Fin 4→ZMod n

def rGrid {n:ℕ} (x:Grid n):Grid n:=fun i=>if i=2 then -x i else x i

theorem rGrid_involution {n:ℕ} (x:Grid n):rGrid (rGrid x)=x:=by
  funext i
  by_cases hi:i=2 <;> simp [rGrid,hi]

def rGridEquiv (n:ℕ):Grid n≃Grid n where
  toFun:=rGrid
  invFun:=rGrid
  left_inv:=rGrid_involution
  right_inv:=rGrid_involution

def reduce {n:ℕ} (x:Alias):Grid n:=fun i=>(x i:ZMod n)

theorem reduce_reflect {n:ℕ} (x:Alias):reduce (reflAlias x)=(rGrid (reduce (n:=n) x)):=by
  funext i
  by_cases hi:i=2 <;> simp [reflAlias,reduce,rGrid,hi]

theorem rGrid_add {n:ℕ} (x y:Grid n):rGrid (x+y)=rGrid x+rGrid y:=by
  funext i
  by_cases hi:i=2 <;> simp [rGrid,hi,neg_add,add_comm]

/-- Finite lattice site permutation is exactly mass preserving,
including every wrap site; no half-open cell reflection shortcut. -/
theorem reflected_grid_mass {E:Type*} [Norm E] (n:ℕ) [NeZero n]
    (v:Grid n→E):
    (∑ x:Grid n,‖v (rGrid x)‖^2)=∑ x:Grid n,‖v x‖^2:=
  Equiv.sum_comp (rGridEquiv n) (fun x=>‖v x‖^2)

end
end XuGap.NativeReflectedGrid947
#print axioms XuGap.NativeReflectedGrid947.rGrid_involution
#print axioms XuGap.NativeReflectedGrid947.reduce_reflect
#print axioms XuGap.NativeReflectedGrid947.rGrid_add
#print axioms XuGap.NativeReflectedGrid947.reflected_grid_mass
