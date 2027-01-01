import ChargeLimit.WhitneyCorner

/-! Multilinear interpolation on the transverse corners. Every high
bit takes the arithmetic mean of the adjacent low-bit values. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

def flip (i : Fin 4) : Equiv.Perm Bit := {
  toFun := fun b => Function.update b i (!(b i))
  invFun := fun b => Function.update b i (!(b i))
  left_inv := by intro b; simp
  right_inv := by intro b; simp
}

def blend (f : Lattice N → ℝ) (x : Lattice N) (b : Bit) :=
  (∑ c : Bit, f (x + offset (meet b c))) / 16

lemma meet_lo (b c : Bit) (i : Fin 4) :
    meet (lo b i) c = lo (meet b c) i := by
  funext j
  by_cases h : j = i
  · simp [meet,h]
  simp [meet,lo_ne h]

lemma meet_hi (b c : Bit) (i : Fin 4) :
    meet (hi b i) c = if c i then hi (meet b c) i else lo (meet b c) i := by
  split <;> rename_i hc <;> funext j <;> by_cases h : j = i <;>
    simp [meet,h,hc,hi_ne,lo_ne]

lemma toggle (b c : Bit) (i : Fin 4) :
    lo (meet b (flip i c)) i = lo (meet b c) i := by
  funext j
  by_cases h : j = i
  · simp [h]
  simp [lo_ne h,meet,flip,Function.update_of_ne h]

lemma blend_root (f : Lattice N → ℝ) (x : Lattice N) : blend f x root = f x := by
  have e (c : Bit) : meet root c = root := by funext i; simp [meet,root]
  simp [blend,e,root_offset]

end ChargeLimit.Whitney
