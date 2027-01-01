import OriginalActualNativeCenteredSiteCore851
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
namespace XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
abbrev Index:=Fin 4→ℤ
variable {n:ℕ} [NeZero n]
def torusShift (x:Site n)(r:Index):Site n:=fun i=>x i+(r i:ZMod n)

theorem existsRadius (x y:Site n):∃ b:ℕ,∃ r:Index,torusShift x r=y ∧ ∀ i,|r i|≤(b:ℤ):=by
  let r:Index:=fun i=>(y i-x i).val
  refine ⟨∑ i:Fin 4,(r i).natAbs,r,?_,?_⟩
  · funext i
    simp [torusShift,r]
  · intro i
    rw [←Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (fun j _=>Nat.zero_le ((r j).natAbs)) (Finset.mem_univ i)
def nativeSupDist (x y:Site n):ℕ:=by
  classical
  exact Nat.find (existsRadius x y)
theorem nativeSupSpec (x y:Site n):∃ r:Index,torusShift x r=y ∧ ∀ i,|r i|≤(nativeSupDist x y:ℤ):=by
  classical
  exact Nat.find_spec (existsRadius x y)

end
end XuGap.ActualNativeFaceSelectorBall851
#print axioms XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec
