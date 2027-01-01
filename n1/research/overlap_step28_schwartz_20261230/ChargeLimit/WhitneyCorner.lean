import ChargeLimit.WhitneyCell

/-! Bit operations and the two types of step of a fine edge. A high
bit crosses the coarse-cell boundary, including the wrapped boundary. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

def lo (b : Bit) (i : Fin 4) := Function.update b i false
def hi (b : Bit) (i : Fin 4) := Function.update b i true
def meet (b c : Bit) : Bit := fun i => b i && c i

@[simp] lemma lo_self (b : Bit) (i : Fin 4) : lo b i i = false := by simp [lo]
@[simp] lemma hi_self (b : Bit) (i : Fin 4) : hi b i i = true := by simp [hi]
lemma lo_ne (h : j ≠ i) (b : Bit) : lo b i j = b j := by simp [lo,h]
lemma hi_ne (h : j ≠ i) (b : Bit) : hi b i j = b j := by simp [hi,h]

lemma lo_eq (h : b i = false) : lo b i = b := by rw [lo,← h,Function.update_eq_self]
lemma hi_eq (h : b i = true) : hi b i = b := by rw [hi,← h,Function.update_eq_self]

lemma lo_comm (b : Bit) (i j : Fin 4) : lo (lo b i) j = lo (lo b j) i := by
  by_cases h : i = j
  · rw [h]
  exact Function.update_comm h _ _ _

lemma hi_offset (b : Bit) (i : Fin 4) :
    offset (N:=N) (hi b i) = offset (lo b i) + unitStep i := by
  funext j
  by_cases h : j = i
  · simp [h,offset,unitStep]
  simp [offset,unitStep,lo_ne h,hi_ne h,h]

lemma step_lo (x : Lattice N) (h : b i = false) :
    node x b + unitStep i = node x (hi b i) := by
  rw [node,node,hi_offset,lo_eq h,add_assoc]

lemma step_hi (x : Lattice N) (h : b i = true) :
    node x b + unitStep i = node (x+unitStep i) (lo b i) := by
  have he := hi_offset (N:=N*2) b i
  rw [hi_eq h] at he
  rw [node,node,he,site_twice]
  abel

lemma double (x : Lattice N) (b : Bit) (i : Fin 4) :
    node (x+unitStep i) b = node x b + unitStep i + unitStep i := by
  rw [node,node,site_twice]
  abel

end ChargeLimit.Whitney
