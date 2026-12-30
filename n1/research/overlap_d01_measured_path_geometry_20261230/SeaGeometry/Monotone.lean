import SeaGeometry.Steps

/-! A signed count per coordinate proves shortestness directly on the torus for monotone lifts of span at most half the period. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n]

def travel (μ : Fin 4) : {x y : Site n} → Walk x y → Bool → ℕ
  | _, _, .idle _, _ => 0
  | _, _, .edge _ ν, b => if b = true ∧ μ = ν then 1 else 0
  | _, _, .rev p, b => travel μ p (!b)
  | _, _, .join p q, b => travel μ p b + travel μ q b

variable {x y z : Site n}

def monotone (p : Walk x y) : Prop :=
  ∀ μ, (travel μ p true = 0 ∨ travel μ p false = 0) ∧
    2 * (travel μ p true + travel μ p false) ≤ n

theorem motion (p : Walk x y) (μ : Fin 4) :
    coord y μ + (travel μ p false : Fin n) = coord x μ + (travel μ p true : Fin n) := by
  induction p with
  | idle a => rfl
  | edge a ν =>
    simp only [step_coord,travel,Bool.false_eq_true,false_and,↓reduceIte,true_and,
      Nat.cast_zero,add_zero]
    split <;> simp
  | rev p h => exact h.symm
  | @join a b c p q hp hq =>
    simp only [travel,Nat.cast_add]
    rw [add_comm (travel μ p false : Fin n),← add_assoc,hq,add_right_comm,
      hp,add_assoc]

theorem length_sum (p : Walk x y) :
    steps p = ∑ μ : Fin 4, (travel μ p true + travel μ p false) := by
  induction p with
  | idle a => simp [steps,travel]
  | edge a ν => simp [steps,travel]
  | rev p h =>
    rw [steps,h]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  | join p q hp hq =>
    rw [steps,hp,hq,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    simp only [travel]
    omega

theorem arc_of_counts (i j : Fin n) (a b : ℕ)
    (he : j + (b : Fin n) = i + (a : Fin n)) (hz : a = 0 ∨ b = 0)
    (hc : 2*(a+b) ≤ n) : arc i j = a+b := by
  rcases hz with rfl|rfl
  · rw [Nat.cast_zero,add_zero] at he
    rw [arc_flip,← he,arc_shift j b (by omega)]
    omega
  · rw [Nat.cast_zero,add_zero] at he
    rw [he,arc_shift i a (by omega)]
    omega

theorem monotone_shortest {p : Walk x y} (h : monotone p) : shortest p := by
  unfold shortest taxi
  rw [length_sum]
  exact Finset.sum_congr rfl fun μ _ =>
    (arc_of_counts _ _ _ _ (motion p μ) (h μ).1 (h μ).2).symm

#print axioms XuGap.SeaGeometry.travel
#print axioms XuGap.SeaGeometry.monotone
#print axioms XuGap.SeaGeometry.motion
#print axioms XuGap.SeaGeometry.length_sum
#print axioms XuGap.SeaGeometry.arc_of_counts
#print axioms XuGap.SeaGeometry.monotone_shortest

end XuGap.SeaGeometry
