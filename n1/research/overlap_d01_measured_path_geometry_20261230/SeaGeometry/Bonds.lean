import SeaGeometry.Steps

/-! Distances to both ends of a link control its position on any path. Orientation is unrestricted. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n]
variable {x y z u v : Site n}

def headSite (l : Link n) : Site n := advance l.1 l.2

def touches (l : Link n) (u : Site n) : Prop := u = l.1 ∨ u = headSite l

def radius (x : Site n) (l : Link n) : ℕ := min (taxi x l.1) (taxi x (headSite l))

theorem head_close (l : Link n) : taxi l.1 (headSite l) ≤ 1 := taxi_step _ _

theorem touch_radius (x : Site n) {l : Link n} {v : Site n} (hv : touches l v) :
    radius x l ≤ taxi x v ∧ taxi x v ≤ radius x l + 1 := by
  have h := head_close l
  have h₁ := taxi_triangle x l.1 (headSite l)
  have h₂ := taxi_triangle x (headSite l) l.1
  rw [taxi_flip (headSite l) l.1] at h₂
  unfold radius
  rcases hv with rfl|rfl <;> omega

theorem radius_triangle (x y : Site n) (l : Link n) :
    radius x l ≤ taxi x y + radius y l := by
  have h₁ := taxi_triangle x y l.1
  have h₂ := taxi_triangle x y (headSite l)
  unfold radius
  omega

theorem via_link (x y : Site n) (l : Link n) :
    taxi x y ≤ radius x l + 1 + radius y l := by
  have h₁ := taxi_triangle x l.1 y
  have h₂ := taxi_triangle x (headSite l) y
  rw [taxi_flip l.1 y] at h₁
  rw [taxi_flip (headSite l) y] at h₂
  have hu := (touch_radius x (l:=l) (v:=l.1) (Or.inl rfl)).2
  have hv := (touch_radius x (l:=l) (v:=headSite l) (Or.inr rfl)).2
  unfold radius at *
  omega

theorem hit_length {p : Walk x y} {l : Link n} (h : 0 < hits l p) :
    radius x l + 1 + radius y l ≤ steps p := by
  induction p with
  | idle => simp [hits] at h
  | edge a μ =>
    by_cases he : (a,μ) = l
    · subst l
      simp [steps,radius,headSite,taxi_self]
    · simp [hits,he] at h
  | rev p ih =>
    have k := ih h
    rw [steps]
    omega
  | @join a b c p q ih jh =>
    rw [hits] at h
    rw [steps]
    have hp := path_length p
    have hq := path_length q
    have hx := radius_triangle a b l
    have hy := radius_triangle c b l
    rw [taxi_flip c b] at hy
    by_cases hl : 0 < hits l p
    · have := ih hl
      omega
    · have := jh (by omega)
      omega

#print axioms XuGap.SeaGeometry.headSite
#print axioms XuGap.SeaGeometry.touches
#print axioms XuGap.SeaGeometry.radius
#print axioms XuGap.SeaGeometry.head_close
#print axioms XuGap.SeaGeometry.touch_radius
#print axioms XuGap.SeaGeometry.radius_triangle
#print axioms XuGap.SeaGeometry.via_link
#print axioms XuGap.SeaGeometry.hit_length

end XuGap.SeaGeometry
