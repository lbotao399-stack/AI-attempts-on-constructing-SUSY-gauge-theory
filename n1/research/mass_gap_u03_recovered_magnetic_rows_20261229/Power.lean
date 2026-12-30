import Recovered.Square

/-! Use the mark radius alone, leaving the entire displacement rate available. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
variable {n k : ℕ} [NeZero n] {a b r t u : ℝ} {s : Selection} {A : Config n}
variable {M : Type} {f : M → ℝ} {z : M → LoopSlot n}

theorem word_power (d : small A u) (ha : 0 ≤ a) (h : coversTwo n a u)
    (p : ∀ m, 0 ≤ f m) (v : ∀ m, (z m).long = true → (n:ℝ) ≤ f m)
    (l : List M) (e : l.length = k) (hk : k = 1 ∨ k = 2) :
    ‖(l.map (sample A z)).prod‖ ≤ rootedWeight a (l.map f).sum * u^k := by
  subst k
  match l with
  | [] => simp at hk
  | [x] =>
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.sum_cons,List.sum_nil,add_zero,List.length_cons,List.length_nil,zero_add,pow_one]
    exact one_factor d ha h x (p x) (v x)
  | [x,y] =>
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.sum_cons,List.sum_nil,add_zero,norm_mul]
    exact two_factor d ha h x y (p x) (p y) v le_rfl
  | _::_::_::_ => simp at hk

#print axioms XuGap.MagneticGrid.Recovered.word_power

end XuGap.MagneticGrid.Recovered
end
