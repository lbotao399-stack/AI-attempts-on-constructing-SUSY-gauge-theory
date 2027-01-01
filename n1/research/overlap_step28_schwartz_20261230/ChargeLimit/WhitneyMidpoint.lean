import ChargeLimit.WhitneyBlend

/-! A pairing of the 16 samples proves the midpoint formula in each
direction without a choice of ordering of the transverse axes. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

lemma choose (x : Lattice N) (b c : Bit) (i : Fin 4) :
    x + offset (meet (hi b i) c) =
      (if c i then x+unitStep i else x) + offset (meet (lo b i) c) := by
  rw [meet_hi,meet_lo]
  split
  · rw [hi_offset]
    abel
  rfl

lemma flip_self (c : Bit) (i : Fin 4) : flip i c i = !(c i) := by simp [flip]

lemma pair (f : Lattice N → ℝ) (x : Lattice N) (b c : Bit) (i : Fin 4) :
    f (x + offset (meet (hi b i) c)) + f (x + offset (meet (hi b i) (flip i c))) =
      f (x + offset (meet (lo b i) c)) +
      f (x + unitStep i + offset (meet (lo b i) c)) := by
  rw [choose,choose,flip_self,meet_lo,meet_lo,toggle]
  cases c i <;> simp [add_comm]

theorem midpoint (f : Lattice N → ℝ) (x : Lattice N) (b : Bit) (i : Fin 4) :
    blend f x (hi b i) = (blend f x (lo b i) + blend f (x+unitStep i) (lo b i)) / 2 := by
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset Bit) = Finset.univ)
    (fun c _ => pair f x b c i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp (flip i) (fun c => f (x + offset (meet (hi b i) c)))] at he
  unfold blend
  linarith only [he]

end ChargeLimit.Whitney
