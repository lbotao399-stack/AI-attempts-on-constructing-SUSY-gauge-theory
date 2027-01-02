import WordSquares

/-! # Arbitrary weights of the spin doublets in the exchange estimate

Zero weights permit exact restriction to any prescribed set of sites.
The degree of a common spectator is two and each open spin has degree one. -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (d : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))

def spinWeight : ℝ := (w.map fun p => d (spinColour p)).prod

def pairWeight : ℝ := (v.map d).prod ^ 2

theorem spinWeight_mate :
    spinWeight d (w.map spinMate) = spinWeight d w := by
  simp [spinWeight,Function.comp_def,spinColour_mate]

theorem spinWeight_delete (a b : List (Component N)) (p : Component N) :
    spinWeight d (a++p::b) = d (spinColour p) * spinWeight d (a++b) := by
  simp only [spinWeight,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  ring

theorem pairWeight_last (p : (Lattice N × Bool) × Fin 3) :
    pairWeight d (v++[p]) = pairWeight d v * d p ^ 2 := by
  simp [pairWeight,mul_pow]

private theorem combine {a b c x y B : ℝ} (ha : (a*x)^2 ≤ B) (hb : (b*y)^2 ≤ B)
    (hc : a*b = c^2) : c^2 * (x*y) ≤ B := by
  rw [← hc,show a*b*(x*y) = (a*x)*(b*y) by ring]
  nlinarith [sq_nonneg (a*x-b*y)]

theorem weight_exchange_first (q : (Lattice N × Bool) × Fin 3)
    (a b : List (Component N)) (p : Component N) {x y B : ℝ}
    (ha : (pairWeight d v * spinWeight d (a++b) * x)^2 ≤ B)
    (hb : (pairWeight d (v++[q]++[spinColour p]) *
      spinWeight d ((a++b).map spinMate) * y)^2 ≤ B) :
    (pairWeight d v * (spinWeight d (a++p::b) * d q))^2 * (x*y) ≤ B := by
  refine combine ha hb ?_
  rw [spinWeight_mate,pairWeight_last,pairWeight_last,spinWeight_delete]
  ring

theorem weight_exchange_second (q : (Lattice N × Bool) × Fin 3)
    (a b : List (Component N)) (p : Component N) {x y B : ℝ}
    (ha : (pairWeight d (v++[q]) * spinWeight d (a++b) * x)^2 ≤ B)
    (hb : (pairWeight d (v++[spinColour p]) *
      spinWeight d ((a++b).map spinMate) * y)^2 ≤ B) :
    (pairWeight d v * (spinWeight d (a++p::b) * d q))^2 * (x*y) ≤ B := by
  refine combine ha hb ?_
  rw [spinWeight_mate,pairWeight_last,pairWeight_last,spinWeight_delete]
  ring

theorem exchange_factorial (k : ℕ) (B : ℝ) :
    (k:ℝ) * ((k-1).factorial * B^2) + (k:ℝ) * ((k-1).factorial * B^2) ≤
      (↑(k+1).factorial : ℝ) * B^2 := by
  cases k with
  | zero => simp [sq_nonneg]
  | succ k =>
    rw [Nat.add_sub_cancel,Nat.factorial_succ (k+1),Nat.factorial_succ k]
    push_cast
    nlinarith [show 0 ≤ (k:ℝ) * (k+1) * (k.factorial:ℝ) * B^2 by positivity]

end
end Paper.Occupied
