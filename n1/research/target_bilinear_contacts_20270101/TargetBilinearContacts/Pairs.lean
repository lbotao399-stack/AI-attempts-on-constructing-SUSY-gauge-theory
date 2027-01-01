import TargetBilinearContacts.Near

/-! Finite support conditions for the two pieces of the torus partition. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology ComplexOrder
noncomputable section
variable {d h : ℝ}
open Classical
theorem piece_meet (hd : 0 < d) (hh : 0 < h) (i : Cell) {x : Space}
    (e : piece hd hh i x ≠ 0) : meet d h (centre h i) x := by
  obtain ⟨S,hS⟩ := box hd x
  have a := hS x (by simp)
  have f (m : Cell) (hm : m ∉ S) : patch hd hh i (x + move d m) = 0 := by
    change profile hd (x + move d m) * _ = 0
    simp [profile, a m hm]
  by_contra k
  apply e
  rw [piece, wrap_sum _ _ _ _ f]
  apply Finset.sum_eq_zero
  intro m _
  by_contra z
  apply k
  refine ⟨m,?_⟩
  rw [show centre h i - x - move d m = -(x + move d m - centre h i) by abel,norm_neg]
  exact active hd hh i z

def roster2 (hd : 0 < d) (hh : 0 < h) := (tiles hd hh) ×ˢ (tiles hd hh)
def touch (d h : ℝ) (z : Cell × Cell) := near d (7*h) (centre h z.1) (centre h z.2)
def closePairs (hd : 0 < d) (hh : 0 < h) := (roster2 hd hh).filter (touch d h)
def farPairs (hd : 0 < d) (hh : 0 < h) := (roster2 hd hh).filter (fun z => ¬touch d h z)

theorem far_patches (hd : 0 < d) (hh : 0 < h) {z : Cell × Cell}
    (e : z ∈ farPairs hd hh) {x y : Space}
    (hx : x ∈ tsupport (patch hd hh z.1)) (hy : y ∈ tsupport (patch hd hh z.2)) :
    ∀ m, h ≤ ‖x - y - move d m‖ := by
  intro m
  by_contra! k
  apply (Finset.mem_filter.mp e).2
  have a := slide (closure_meet hd hh _ hx) (closure_meet hd hh _ hy)
    (show near d h x y from ⟨m,k⟩)
  rwa [show h+6*h = 7*h by ring] at a

def coeff (hd : 0 < d) (hh : 0 < h) (z : Cell × Cell) (x y : Space) : ℂ :=
  piece hd hh z.1 x * piece hd hh z.2 y

theorem support_close (hd : 0 < d) (hh : 0 < h) {z : Cell × Cell}
    (e : z ∈ closePairs hd hh) {x y : Space} (g : coeff hd hh z x y ≠ 0) :
    near d (13*h) x y := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp g
  have t := slide (reverse (piece_meet hd hh _ a)) (reverse (piece_meet hd hh _ b))
    ((Finset.mem_filter.mp e).2 : near d (7*h) (centre h z.1) (centre h z.2))
  rwa [show 7*h+6*h = 13*h by ring] at t

theorem support_far (hd : 0 < d) (hh : 0 < h) {z : Cell × Cell}
    (e : z ∈ farPairs hd hh) {x y : Space} (g : near d h x y) :
    coeff hd hh z x y = 0 := by
  by_contra k
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp k
  apply (Finset.mem_filter.mp e).2
  have t := slide (piece_meet hd hh _ a) (piece_meet hd hh _ b) g
  rwa [show h+6*h = 7*h by ring] at t

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.piece_meet
#print axioms TargetBilinearContacts.roster2
#print axioms TargetBilinearContacts.touch
#print axioms TargetBilinearContacts.closePairs
#print axioms TargetBilinearContacts.farPairs
#print axioms TargetBilinearContacts.far_patches
#print axioms TargetBilinearContacts.coeff
#print axioms TargetBilinearContacts.support_close
#print axioms TargetBilinearContacts.support_far
