import ChargeLimit.WhitneyKinetic

/-! Polarize the deficit. The derivative is of the minimized action
itself since the minimizing curvature is linear in the prescribed links. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def wilson (A B : Edges N) := pairFaces (curl A) (curl B)
def induced (A B : Edges N) := pairFaces (minimizing N A) (minimizing N B)
def remainder (A B : Edges N) := wilson A B - induced A B

lemma symmetric (A B : Edges N) : remainder A B = remainder B A := by
  unfold remainder wilson induced
  rw [symmetry (curl A),symmetry (minimizing N A)]

lemma rem_sub (A B D : Edges N) : remainder (A-B) D = remainder A D - remainder B D := by
  unfold remainder wilson induced
  rw [curl_sub,map_sub,sub_left,sub_left]
  ring

lemma rem_diag (A : Edges N) : remainder A A = energy A - schur A := by
  rw [remainder,wilson,induced,self,self]
  rfl

lemma rem_nonneg (A : Edges N) : 0 ≤ remainder A A := by
  rw [rem_diag]
  exact (kinetic A).1

lemma rem_le (A : Edges N) : remainder A A ≤ 262160 * slope (curl A) := by
  rw [rem_diag]
  exact (kinetic A).2

lemma rem_add (A B D : Edges N) : remainder (A+B) D = remainder A D + remainder B D := by
  rw [← sub_eq_iff_eq_add,← rem_sub,add_sub_cancel_right]

lemma rem_scale (A B : Edges N) (t : ℝ) :
    remainder (t • A) B = t * remainder A B := by
  unfold remainder wilson induced
  rw [map_smul,show curl (t • A) = t • curl A from map_smul (exterior N) _ _,
    scale_left,scale_left,mul_sub]

lemma polar (A B : Edges N) (t : ℝ) :
    remainder (A+t • B) (A+t • B) =
      remainder A A + 2 * t * remainder A B + t^2 * remainder B B := by
  rw [rem_add,rem_scale,symmetric A (A+_),symmetric B (A+_),rem_add,rem_add,
    rem_scale,rem_scale,symmetric B A]
  ring

end ChargeLimit.Whitney
