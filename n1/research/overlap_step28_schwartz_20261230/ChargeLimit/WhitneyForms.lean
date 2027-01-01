import ChargeLimit.WhitneyCell

/-! Real cochains in the linearization of the Wilson action. Curvature
sums will count both orders of a plane throughout. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

abbrev Sites (N : ℕ+) := Lattice N
abbrev Scalar (N : ℕ+) := Sites N → ℝ
abbrev Edges (N : ℕ+) := Fin 4 → Scalar N
abbrev Faces (N : ℕ+) := Fin 4 → Fin 4 → Scalar N

def diff (i : Fin 4) (f : Scalar N) : Scalar N := fun x => f (x + unitStep i) - f x
def grad (f : Scalar N) : Edges N := fun i => diff i f
def curl (A : Edges N) : Faces N := fun i j => diff i (A j) - diff j (A i)

lemma delta (A : Edges N) (i j : Fin 4) (x : Sites N) :
    curl A i j x = (A j (x+unitStep i) - A j x) - (A i (x+unitStep j) - A i x) := rfl
lemma skew (A : Edges N) (i j : Fin 4) : curl A j i = -curl A i j := neg_sub _ _ |>.symm
lemma diag (A : Edges N) (i : Fin 4) : curl A i i = 0 := sub_self _

lemma commute (f : Scalar N) (i j : Fin 4) : diff i (diff j f) = diff j (diff i f) := by
  funext x
  simp only [diff]
  rw [add_right_comm x (unitStep i)]
  ring

lemma curl_grad (f : Scalar N) : curl (grad f) = 0 := by
  funext i j
  exact sub_eq_zero.mpr (commute f i j)

lemma diff_sub (f g : Scalar N) (i : Fin 4) : diff i (f-g) = diff i f - diff i g := by
  funext x
  simp only [diff,Pi.sub_apply]
  ring

lemma curl_sub (A B : Edges N) : curl (A-B) = curl A - curl B := by
  funext i j
  simp only [curl,Pi.sub_apply,diff_sub]
  abel

theorem closed (A : Edges N) (i j k : Fin 4) :
    diff k (curl A i j) = diff i (curl A k j) - diff j (curl A k i) := by
  simp only [curl,diff_sub]
  rw [commute (A j) k,commute (A i) k,commute (A k) i]
  abel

end ChargeLimit.Whitney
