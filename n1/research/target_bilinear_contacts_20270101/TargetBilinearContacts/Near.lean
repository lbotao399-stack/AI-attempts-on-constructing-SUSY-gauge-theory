import TargetBilinearContacts.Torus

/-! All distances include every period translate. Patches have radius three times the auxiliary length. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology ComplexOrder
noncomputable section
variable {d h : ℝ}
def near (d r : ℝ) (x y : Space) : Prop :=
  ∃ k : Cell, ‖x - y - move d k‖ < r

def meet (d h : ℝ) (x y : Space) : Prop :=
  ∃ k : Cell, ‖x - y - move d k‖ ≤ 3*h

theorem move_sub (d : ℝ) (m n : Cell) :
    move d (m-n) = move d m - move d n := by
  ext j
  change d * ((m j - n j : ℤ) : ℝ) = d * (m j : ℝ) - d * (n j : ℝ)
  rw [Int.cast_sub,mul_sub]

theorem move_zero (d : ℝ) : move d 0 = 0 := by
  simpa only [sub_self] using move_sub d 0 0

theorem reverse {x y : Space} (e : meet d h x y) : meet d h y x := by
  obtain ⟨a,ha⟩ := e
  refine ⟨0-a,?_⟩
  rw [move_sub,move_zero,show y-x-(0-move d a) = -(x-y-move d a) by abel, norm_neg]
  exact ha

theorem slide {x y u v : Space} {r : ℝ} (hx : meet d h u x) (hy : meet d h v y)
    (e : near d r x y) : near d (r+6*h) u v := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨k,hk⟩ := e
  refine ⟨k+(a-b),?_⟩
  rw [move_sum, move_sub, show u-v-(move d k+(move d a-move d b)) =
    (x-y-move d k) + (u-x-move d a) - (v-y-move d b) by abel]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  apply lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _)
  linarith

def centre (h : ℝ) (i : Cell) : Space := -move h i

theorem active (hd : 0 < d) (hh : 0 < h) (i : Cell) {x : Space}
    (e : patch hd hh i x ≠ 0) : ‖x - centre h i‖ ≤ 3*h := by
  rw [centre,sub_neg_eq_add]
  by_contra! k
  apply e
  change profile hd x * profile hh (x + move h i) = 0
  have t : (window hh) (x + move h i) = 0 := by
    apply (window hh).zero_of_le_dist
    rw [dist_zero_right]
    exact k.le
  simp [profile,t]

theorem closure_meet (hd : 0 < d) (hh : 0 < h) (i : Cell) {x : Space}
    (e : x ∈ tsupport (patch hd hh i)) : meet d h (centre h i) x := by
  apply reverse
  refine ⟨0,?_⟩
  rw [move_zero, sub_zero]
  exact closure_minimal (s := Function.support (patch hd hh i))
    (t := {z | ‖z - centre h i‖ ≤ 3*h}) (fun _ hz => active hd hh i hz)
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const) e

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.near
#print axioms TargetBilinearContacts.meet
#print axioms TargetBilinearContacts.move_sub
#print axioms TargetBilinearContacts.move_zero
#print axioms TargetBilinearContacts.reverse
#print axioms TargetBilinearContacts.slide
#print axioms TargetBilinearContacts.centre
#print axioms TargetBilinearContacts.active
#print axioms TargetBilinearContacts.closure_meet
