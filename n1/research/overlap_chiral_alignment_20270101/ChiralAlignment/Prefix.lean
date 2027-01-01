import ChiralAlignment.Limit

/-! The product at level zero factors through the remaining suffix. No inverse is used on the suffix odd channel. -/

noncomputable section

open Filter Topology Set Function
open Complex ChargedWave
namespace ChiralAlignment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def turn (r : ℝ) (w : V × V) := (mixBy r w.1 w.2,mixBy r w.2 w.1)

theorem turn_mul (r t : ℝ) (w : V × V) : turn r (turn t w) = turn (r*t) w := by
  ext <;> simp only [turn,mixBy,Complex.ofReal_mul] <;> module

theorem turn_one (w : V × V) : turn 1 w = w := by simp [turn,change_one]

theorem turn_map (f : V →ₗ[ℂ] W) (r : ℝ) (w : V × V) :
    Prod.map f f (turn r w) = turn r (Prod.map f f w) := by
  simp only [turn,mixBy,Prod.map,map_smul,map_add,map_sub]

variable {s : ℕ → Step} {q N : ℕ}

/-- G at the two ends of the finite product. -/
def total (s : ℕ → Step) (N : ℕ) (w : V × V) := turn (tail s 0 N) w

theorem multiply (h : q ≤ N) (s : ℕ → Step) :
    tail s 0 q * tail s q N = tail s 0 N :=
  Finset.prod_Ico_consecutive _ (Nat.zero_le q) h

theorem finite_split (s : ℕ → Step) (h : q ≤ N) (w : V × V) :
    total s q (turn (tail s q N) w) = total s N w := by
  rw [total,turn_mul,multiply h,total]

theorem solve (r : tail s 0 q ≠ 0) (h : q ≤ N) (w : V × V) :
    turn (tail s 0 q)⁻¹ (total s N w) = turn (tail s q N) w := by
  rw [← finite_split s h,total,turn_mul,inv_mul_cancel₀ r,turn_one]

theorem channel {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (s : ℕ → Step) (q N : ℕ) (e : even s q N ≠ 0) (w : U × U) :
    intrinsic s q N w.1 w.2 = turn (tail s q N) w :=
  Prod.ext (undo s q N w.1 w.2 e).1 (undo s q N w.1 w.2 e).2

theorem terminal (s : ℕ → Step) (N : ℕ) (w : V × V) :
    turn (tail s N N) w = w := by simp [tail,turn_one]

end ChiralAlignment

#print axioms ChiralAlignment.turn_mul
#print axioms ChiralAlignment.turn_one
#print axioms ChiralAlignment.turn_map
#print axioms ChiralAlignment.multiply
#print axioms ChiralAlignment.finite_split
#print axioms ChiralAlignment.solve
#print axioms ChiralAlignment.channel
#print axioms ChiralAlignment.terminal
