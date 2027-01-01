import ChargeLimit.WhitneyForms

/-! Unnormalized square sums and their translation invariance. All
ordered orientations are included, so diagonal entries contribute zero. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def mass (f : Scalar N) := ∑ x, (f x)^2
def action (F : Faces N) := ∑ i, ∑ j, mass (F i j)
def energy (A : Edges N) := action (curl A)
def vary (f : Scalar N) := ∑ k, mass (diff k f)
def slope (F : Faces N) := ∑ i, ∑ j, vary (F i j)

lemma pos (f : Scalar N) : 0 ≤ mass f := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma positive (F : Faces N) : 0 ≤ action F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pos _
lemma varies (f : Scalar N) : 0 ≤ vary f := Finset.sum_nonneg fun _ _ => pos _
lemma variation (F : Faces N) : 0 ≤ slope F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => varies _

lemma shift {M : Type} [AddCommMonoid M] (f : Sites N → M) (z : Sites N) :
    ∑ x, f (x+z) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight z) f

lemma translated (f : Scalar N) (z : Sites N) :
    mass (fun x => f (x+z)) = mass f := shift (fun x => f x ^ 2) z

lemma component (F : Faces N) (i j : Fin 4) : mass (F i j) ≤ action F :=
  (Finset.single_le_sum (f:=fun j => mass (F i j)) (fun _ _ => pos _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j, mass (F i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => pos _) (Finset.mem_univ i))

lemma direction_le (f : Scalar N) (i : Fin 4) : mass (diff i f) ≤ vary f :=
  Finset.single_le_sum (f:=fun i => mass (diff i f)) (fun _ _ => pos _) (Finset.mem_univ i)

lemma cell_le (f : Scalar (N*2)) (b : Bit) :
    mass (fun x : Sites N => f (node x b)) ≤ mass f := by
  rw [mass,mass,sum (fun y => f y ^ 2)]
  exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
    (f:=fun c => (f (node x c))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)

end ChargeLimit.Whitney
