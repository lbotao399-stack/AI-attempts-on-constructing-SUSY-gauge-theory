import ChargeLimit.WhitneyCurl

/-! Averaging the four corners in two directions counts every site
four times, with no issue at the identified endpoints of a period. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

def sweep (i : Fin 4) (f : Bit → ℝ) (b : Bit) := f (lo b i) + f (hi b i)

theorem sum_sweep (i : Fin 4) (f : Bit → ℝ) :
    ∑ b, sweep i f b = 2 * ∑ b, f b := by
  have he (b : Bit) : sweep i f b = f b + f (flip i b) := by
    cases h : b i with
    | false =>
      have e : flip i b = hi b i := by simp [flip,hi,h]
      rw [sweep,e,lo_eq h]
    | true =>
      have e : flip i b = lo b i := by simp [flip,lo,h]
      rw [sweep,e,hi_eq h,add_comm]
  simp only [he,Finset.sum_add_distrib,Equiv.sum_comp (flip i) f,two_mul]

lemma next_node (x : Lattice N) (b : Bit) (i : Fin 4) :
    node x (lo b i) + unitStep i = node x (hi b i) := by
  rw [step_lo x (lo_self b i)]
  simp [hi,lo]

lemma transverse (x : Lattice N) (b : Bit) (h : i ≠ j) :
    node x (lo (lo b i) j) + unitStep i = node x (lo (hi b i) j) := by
  rw [lo_comm b i j,next_node,lo_high h]

theorem each (f : Sites (N*2) → ℝ) (x : Lattice N) (b : Bit) (h : i ≠ j) :
    let y := node x (lo (lo b i) j)
    f y + f (y+unitStep i) + f (y+unitStep j) + f (y+unitStep i+unitStep j) =
      sweep i (sweep j (fun c => f (node x c))) b := by
  dsimp only
  rw [transverse x b h,next_node,next_node]
  simp only [sweep]
  ring

end ChargeLimit.Whitney
