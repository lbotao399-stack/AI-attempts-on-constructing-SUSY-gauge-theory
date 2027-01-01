import TargetEnclosingTest.Partition
import TargetEnclosingTest.Volume

/-! Each chosen frame isolates a whole small box from every spectator box. The parameter is independent of the centers and of the radius. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def Covers (J : Type*) [Fintype J] (c : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (x : J → E4) (y : E4),
    (∀ j, r/8 ≤ dist y (x j)) →
      ∃ i : Fin (menu J), ∀ j, 4*(c*r) ≤ |clock i (y - x j)|

theorem covers (J : Type*) [Fintype J] : ∃ c : ℝ, 0 < c ∧ c ≤ 1/16 ∧ Covers J c := by
  obtain ⟨δ,p,m⟩ := simultaneous J
  refine ⟨min (δ/32) (1/16),by positivity,min_le_right _ _,?_⟩
  intro r q x y d
  obtain ⟨i,b⟩ := m fun j => y-x j
  refine ⟨i,fun j => le_trans ?_ (b j)⟩
  have e := d j
  rw [dist_eq_norm] at e
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left (δ/32) (1/16)) q.le]

theorem clock_dist {k : ℕ} (i : Fin k) (x y : E4) :
    |clock i x - clock i y| ≤ dist x y := by
  have q := PiLp.norm_apply_le (frame i x - frame i y) 0
  rwa [dist_eq_norm, ← (frame i).norm_map (x-y),map_sub,
    ← Real.norm_eq_abs, show clock i x - clock i y = (frame i x - frame i y) 0 from rfl]

def Isolated (x : J → E4) {k : ℕ} (i : Fin k) (w : ℝ) (y : E4) : Prop :=
  ∀ z : E4, dist z y ≤ w → ∀ j v, dist v (x j) ≤ w →
    w ≤ |clock i z - clock i v|

omit [Fintype J] in
theorem robust {x : J → E4} {k : ℕ} {i : Fin k} {w : ℝ} {y : E4}
    (b : ∀ j, 3*w ≤ |clock i (y - x j)|) : Isolated x i w y := by
  intro z d j v e
  have l := b j
  rw [clock,map_sub,PiLp.sub_apply] at l
  change 3*w ≤ |clock i y - clock i (x j)| at l
  have m := abs_le.mp ((clock_dist i z y).trans d)
  have n := abs_le.mp ((clock_dist i v (x j)).trans e)
  rcases le_total (clock i y) (clock i (x j)) with a|a
  · rw [abs_of_nonpos (by linarith)] at l
    linarith [neg_le_abs (clock i z-clock i v)]
  · rw [abs_of_nonneg (by linarith)] at l
    linarith [le_abs_self (clock i z-clock i v)]

theorem margin {x : J → E4} {w : ℝ} (p : 0 < w) {i : Fin (menu J)} {y : E4}
    (b : y ∈ tsupport (patch x p i)) : Isolated x i w y :=
  robust (patch_support p i b)

theorem on_collar {c r : ℝ} (h : Covers J c) (l : 0 < c) (p : 0 < r)
    {A : Finset J} {x : J → E4} (s : Cross A x r) (v : I4 → ℂ)
    {i j k : I4} {y : E4} (a : y ∈ tsupport (tensor A x p v i j k)) :
    ∑ b, patch x (mul_pos l p) b y = 1 :=
  patch_sum _ (h r p x y (distant p v s a))

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Covers
#print axioms TargetEnclosingTest.covers
#print axioms TargetEnclosingTest.clock_dist
#print axioms TargetEnclosingTest.Isolated
#print axioms TargetEnclosingTest.robust
#print axioms TargetEnclosingTest.margin
#print axioms TargetEnclosingTest.on_collar
