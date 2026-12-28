import MarkedHistory

/-!
# Two sheets in every direction of the periodic magnetic box
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]

def baseCell (y : ZMod (2*n)) : ZMod n := y.val
def secondCell (y : ZMod (2*n)) : Bool := decide (n ≤ y.val)

def cellEquiv (n : ℕ) [NeZero n] : ZMod (2*n) ≃ ZMod n × Bool where
  toFun y := (baseCell y,secondCell y)
  invFun z := ((z.1.val + if z.2 then n else 0:ℕ) : ZMod (2*n))
  left_inv y := by
    have h := y.val_lt
    have e : y.val % n + (if n ≤ y.val then n else 0) = y.val := by
      split
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega),add_zero]
    simp only [baseCell,secondCell,decide_eq_true_eq,ZMod.val_natCast,e,ZMod.natCast_zmod_val]
  right_inv z := by
    rcases z with ⟨z,_|_⟩ <;> have h := z.val_lt
    · change (baseCell ((z.val+0:ℕ):ZMod (2*n)),secondCell ((z.val+0:ℕ):ZMod (2*n))) = (z,false)
      rw [Nat.add_zero,baseCell,secondCell,ZMod.val_natCast_of_lt (by omega),ZMod.natCast_zmod_val,
        decide_eq_false (by omega)]
    · change (baseCell ((z.val+n:ℕ):ZMod (2*n)),secondCell ((z.val+n:ℕ):ZMod (2*n))) = (z,true)
      rw [baseCell,secondCell,ZMod.val_natCast_of_lt (by omega),Nat.cast_add,ZMod.natCast_zmod_val,
        ZMod.natCast_self,add_zero,decide_eq_true (by omega)]

def coverCell (n : ℕ) [NeZero n] :
    FlatSite (2*n) ≃ FlatSite n × (Fin 4 → Bool) where
  toFun y := (fun i => baseCell (y i),fun i => secondCell (y i))
  invFun z i := (cellEquiv n).symm (z.1 i,z.2 i)
  left_inv y := funext fun i => (cellEquiv n).symm_apply_apply (y i)
  right_inv z := Prod.ext
    (funext fun i => congrArg Prod.fst ((cellEquiv n).apply_symm_apply (z.1 i,z.2 i)))
    (funext fun i => congrArg Prod.snd ((cellEquiv n).apply_symm_apply (z.1 i,z.2 i)))

theorem cover_sum (f : FlatSite n → ℝ) :
    ∑ y : FlatSite (2*n), f ((coverCell n y).1) = 16*∑ x, f x := by
  rw [Equiv.sum_comp (coverCell n) (fun z => f z.1),Fintype.sum_prod_type]
  simp [Fintype.card_fun,Finset.mul_sum]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_sum
