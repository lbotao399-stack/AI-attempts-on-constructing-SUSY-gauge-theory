import SectorFourth.Decay

/-! Separate time translates from their reflections and give each subtracted term a distinct spatial velocity. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate

def speed (i : Site) (m : Bool) : ℝ := if m then i.val + 1 else 0

def orient : Vertex → ℝ
  | .inl _ => -1
  | .inr _ => 1

def point : Vertex → Site × Bool
  | .inl a | .inr a => a

def offset (x : Vertex) : ℝ := orient x * (point x).1.val

def spatial (x : Vertex) : ℝ := speed (point x).1 (point x).2

def centre (n : ℕ) (x : Vertex) : Position :=
  plane (radius n * orient x + offset x) (radius n * spatial x)

theorem centre_diff (n : ℕ) (x y : Vertex) :
    centre n x - centre n y = plane
      (radius n * (orient x - orient y) + (offset x - offset y))
      (radius n * (spatial x - spatial y)) := by
  rw [centre,centre,plane_sub]
  rw [mul_sub,mul_sub,add_sub_add_comm]

theorem drift {i j : Site} {m n : Bool} (hi : i ≠ j) (hm : m || n) :
    speed i m - speed j n ≠ 0 := by
  cases m <;> cases n <;> simp [speed] at hm ⊢
  · linarith [Nat.cast_nonneg (α := ℝ) j.val]
  · positivity
  · intro e
    exact hi (Fin.ext (by have e' := sub_eq_zero.mp e; exact_mod_cast e'))

theorem across (a b : Leg) :
    orient (vertex (.inl a)) - orient (vertex (.inr b)) ≠ 0 := by
  norm_num [vertex,orient]

theorem back (a b : Leg) :
    orient (vertex (.inr a)) - orient (vertex (.inl b)) ≠ 0 := by
  norm_num [vertex,orient]

#print axioms SectorFourth.speed
#print axioms SectorFourth.orient
#print axioms SectorFourth.point
#print axioms SectorFourth.offset
#print axioms SectorFourth.spatial
#print axioms SectorFourth.centre
#print axioms SectorFourth.centre_diff
#print axioms SectorFourth.drift
#print axioms SectorFourth.across
#print axioms SectorFourth.back

end SectorFourth
end
