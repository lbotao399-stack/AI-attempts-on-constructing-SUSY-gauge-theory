import SeaGeometry.Circle

/-! The sum metric controls lengths. Coordinate tubes give the periodic maximum-distance test used to separate the paths. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ}

def taxi (x y : Site n) : ℕ :=
  ∑ μ : Fin 4, arc (coord x μ) (coord y μ)

def tube (R : ℕ) (x y : Site n) : Prop :=
  ∀ μ, arc (coord x μ) (coord y μ) ≤ R

theorem taxi_self (x : Site n) : taxi x x = 0 := by simp [taxi,arc_refl]

theorem taxi_flip (x y : Site n) : taxi x y = taxi y x :=
  Finset.sum_congr rfl fun _ _ => arc_flip _ _

theorem taxi_triangle (x y z : Site n) : taxi x z ≤ taxi x y + taxi y z := by
  unfold taxi
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => arc_triangle _ _ _

theorem tube_flip {R : ℕ} {x y : Site n} : tube R x y ↔ tube R y x := by
  unfold tube
  apply forall_congr'
  intro μ
  rw [arc_flip]

theorem taxi_max {R : ℕ} {x y : Site n} (h : tube R x y) : taxi x y ≤ 4*R := by
  calc
    _ ≤ ∑ _μ : Fin 4, R := Finset.sum_le_sum fun μ _ => h μ
    _ = _ := by simp

theorem tube_of_taxi {R : ℕ} {x y : Site n} (h : taxi x y ≤ R) : tube R x y := by
  intro μ
  exact le_trans (Finset.single_le_sum (f:=fun ν => arc (coord x ν) (coord y ν))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)) h

theorem tube_triangle {R S : ℕ} {x y z : Site n} (h : tube R x y) (k : tube S y z) :
    tube (R+S) x z :=
  fun μ => (arc_triangle _ (coord y μ) _).trans (Nat.add_le_add (h μ) (k μ))

variable [NeZero n]

theorem step_coord (x : Site n) (μ ν : Fin 4) :
    coord (advance x μ) ν = coord x ν + if ν = μ then (1 : Fin n) else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [coord,advance]

theorem taxi_step (x : Site n) (μ : Fin 4) : taxi x (advance x μ) ≤ 1 := by
  unfold taxi
  rw [Finset.sum_eq_single μ]
  · rw [step_coord,if_pos rfl]
    exact arc_one _
  · intro ν _ h
    rw [step_coord,if_neg h,add_zero,arc_refl]
  · simp

#print axioms XuGap.SeaGeometry.taxi
#print axioms XuGap.SeaGeometry.tube
#print axioms XuGap.SeaGeometry.taxi_self
#print axioms XuGap.SeaGeometry.taxi_flip
#print axioms XuGap.SeaGeometry.taxi_triangle
#print axioms XuGap.SeaGeometry.tube_flip
#print axioms XuGap.SeaGeometry.taxi_max
#print axioms XuGap.SeaGeometry.tube_of_taxi
#print axioms XuGap.SeaGeometry.tube_triangle
#print axioms XuGap.SeaGeometry.step_coord
#print axioms XuGap.SeaGeometry.taxi_step

end XuGap.SeaGeometry
