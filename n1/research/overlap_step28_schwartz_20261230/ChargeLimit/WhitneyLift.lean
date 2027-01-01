import ChargeLimit.WhitneyMidpoint
import ChargeLimit.WhitneyDown

/-! An explicit right inverse for the designated two-link paths.
Interpolation uses just the coordinates transverse to the edge. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def lookup (v : Sites N → Bit → ℝ) : Scalar (N*2) :=
  fun y => v ((cells N).symm y).1 ((cells N).symm y).2

lemma lookup_node (v : Sites N → Bit → ℝ) (x : Sites N) (b : Bit) :
    lookup v (node x b) = v x b := by
  rw [lookup,← cells_apply,Equiv.symm_apply_apply]

def up (A : Edges N) : Edges (N*2) :=
  fun j => lookup fun x b => blend (A j) x (lo b j) / 2

def spread (F : Faces N) : Faces (N*2) :=
  fun i j => lookup fun x b => blend (F i j) x (lo (lo b i) j) / 4

lemma up_node (A : Edges N) (j : Fin 4) (x : Sites N) (b : Bit) :
    up A j (node x b) = blend (A j) x (lo b j) / 2 := lookup_node _ _ _

lemma spread_node (F : Faces N) (i j : Fin 4) (x : Sites N) (b : Bit) :
    spread F i j (node x b) = blend (F i j) x (lo (lo b i) j) / 4 := lookup_node _ _ _

lemma lo_hi (b : Bit) (i : Fin 4) : lo (hi b i) i = lo b i := by simp [lo,hi]
lemma lo_root (i : Fin 4) : lo root i = root := lo_eq rfl

theorem halves (A : Edges N) (x : Sites N) (i : Fin 4) :
    up A i (fineSite x) = A i x / 2 ∧ up A i (fineSite x + unitStep i) = A i x / 2 := by
  rw [← at_root x,step_lo x (show root i = false from rfl),up_node,up_node,
    lo_hi,lo_root,blend_root]
  exact ⟨rfl,rfl⟩

theorem down_up (A : Edges N) : down (up A) = A := by
  funext i x
  rw [down_formula,(halves A x i).1,(halves A x i).2]
  ring

end ChargeLimit.Whitney
