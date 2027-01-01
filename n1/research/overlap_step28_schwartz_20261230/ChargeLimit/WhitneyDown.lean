import ChargeLimit.WhitneyForms

/-! Linearized designated paths at arbitrary offsets. The sum of four
fine face curls equals the coarse curl across every wrapped square. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def along (f : Scalar N) (i : Fin 4) : Scalar N := fun x => f x + f (x+unitStep i)

def downAt (a : Edges (N*2)) (z : Sites (N*2)) : Edges N :=
  fun i x => along (a i) i (fineSite x + z)

def down (a : Edges (N*2)) : Edges N := downAt a 0

theorem down_formula (a : Edges (N*2)) (i : Fin 4) (x : Sites N) :
    down a i x = a i (fineSite x) + a i (fineSite x + unitStep i) := by
  rw [down,downAt,along,add_zero]

lemma down_grad (f : Scalar (N*2)) :
    down (grad f) = grad (fun x => f (fineSite x)) := by
  funext i x
  rw [down_formula]
  simp only [grad,diff,site_twice]
  abel

def tile (F : Faces N) (i j : Fin 4) (x : Sites N) :=
  F i j x + F i j (x+unitStep i) + F i j (x+unitStep j) +
    F i j (x+unitStep i+unitStep j)

lemma tile_eq (a : Edges N) (i j : Fin 4) (x : Sites N) : tile (curl a) i j x =
    (along (a j) j (x+unitStep i+unitStep i) - along (a j) j x) -
    (along (a i) i (x+unitStep j+unitStep j) - along (a i) i x) := by
  simp only [tile,delta,along]
  rw [add_right_comm (x+unitStep i) (unitStep j),add_right_comm x (unitStep j),
    add_right_comm (x+unitStep j) (unitStep j),add_right_comm x (unitStep j)]
  abel

theorem block (a : Edges (N*2)) (z : Sites (N*2)) (i j : Fin 4) (x : Sites N) :
    curl (downAt a z) i j x = tile (curl a) i j (fineSite x + z) := by
  have h (k : Fin 4) : fineSite (x+unitStep k) + z =
      fineSite x + z + unitStep k + unitStep k := by rw [site_twice]; abel
  simp only [delta,downAt,h,tile_eq]

theorem four (a : Edges (N*2)) (i j : Fin 4) (x : Sites N) :
    curl (down a) i j x = tile (curl a) i j (fineSite x) := by
  rw [down,block,add_zero]

end ChargeLimit.Whitney
